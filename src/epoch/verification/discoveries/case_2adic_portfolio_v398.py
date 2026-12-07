#!/usr/bin/env python3
"""Scan official half-integral CPDs for reverse 2-adic tangent transfer."""

from __future__ import annotations
import argparse,hashlib,json,re
from fractions import Fraction
from pathlib import Path

TOKEN=re.compile(r"([+-])(?:(\d+)(?:/(\d+))?)?([abm])(\d+)$")

def form(text,letter):
 text=text.replace(' ','').replace('*','')
 if text=='0':return []
 if text[0] not in '+-':text='+'+text
 out={}
 for token in re.findall(r'[+-][^+-]+',text):
  m=TOKEN.fullmatch(token)
  if not m or m.group(4)!=letter:raise ValueError(token)
  s,n,d,_,i=m.groups();v=Fraction(int(n or 1),int(d or 1));out[int(i)-1]=out.get(int(i)-1,Fraction())+(-v if s=='-' else v)
 width=max(out,default=-1)+1;return [out.get(i,Fraction()) for i in range(width)]
def pad(row,n):return row+[Fraction()]*(n-len(row))
def parse(path):
 U=[];V=[];cs=[]
 for raw in path.read_text().splitlines():
  line=raw.split('#',1)[0].strip()
  if not line:continue
  m=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\(([^()]*)\)\s*;?',line)
  if m:U.append(form(m.group(2),'a'));V.append(form(m.group(3),'b'));continue
  m=re.fullmatch(r'c(\d+)\s*=\s*(.*?)\s*;?',line)
  if m:cs.append((int(m.group(1))-1,form(m.group(2),'m')));continue
  raise ValueError(line)
 r=len(U);na=max(map(len,U));nb=max(map(len,V));nw=max((k for k,_ in cs),default=-1)+1
 U=[pad(x,na) for x in U];V=[pad(x,nb) for x in V];W=[[Fraction() for _ in range(nw)] for _ in range(r)]
 for k,col in cs:
  col=pad(col,r)
  for q in range(r):W[q][k]=col[q]
 return U,V,W
def indices(mask):
 while mask:
  b=(mask&-mask).bit_length()-1;yield b;mask^=1<<b
def ten(a,b,c,dims):
 _,nb,nc=dims;z=0
 for i in indices(a):
  for j in indices(b):
   for k in indices(c):z^=1<<((i*nb+j)*nc+k)
 return z
def bits(row):return sum((int(x)&1)<<i for i,x in enumerate(row))
def exact_target(M):
 U,V,W=M;D={};
 for q in range(len(U)):
  for i,x in enumerate(U[q]):
   if not x:continue
   for j,y in enumerate(V[q]):
    if not y:continue
    for k,z in enumerate(W[q]):
     if z:D[(i,j,k)]=D.get((i,j,k),Fraction())+x*y*z
 if any(x.denominator!=1 for x in D.values()):raise ArithmeticError('nonintegral target')
 return D
def target_bits(D,dims):
 _,nb,nc=dims;return sum((int(v)&1)<<((i*nb+j)*nc+k) for (i,j,k),v in D.items() if int(v)&1)
def tangent(points,dims,target):
 na,nb,nc=dims;B={};G=[]
 for q,(a,b,c) in enumerate(points):
  for i in range(na):G.append((q,0,i,ten(1<<i,b,c,dims)))
  for j in range(nb):G.append((q,1,j,ten(a,1<<j,c,dims)))
  for k in range(nc):G.append((q,2,k,ten(a,b,1<<k,dims)))
 for idx,(*_,x) in enumerate(G):
  tr=1<<idx
  while x:
   p=x.bit_length()-1
   if p in B:x^=B[p][0];tr^=B[p][1]
   else:B[p]=(x,tr);break
 x=target;tr=0
 while x:
  p=x.bit_length()-1
  if p not in B:break
  x^=B[p][0];tr^=B[p][1]
 if x:return len(B),None
 D=[[0,0,0] for _ in points]
 for idx,(q,m,p,_) in enumerate(G):
  if (tr>>idx)&1:D[q][m]|=1<<p
 return len(B),tuple(map(tuple,D))
def dual(points,D,dims):
 base=linear=0
 for p,d in zip(points,D):
  base^=ten(*p,dims);linear^=ten(d[0],p[1],p[2],dims)^ten(p[0],d[1],p[2],dims)^ten(p[0],p[1],d[2],dims)
 return base,linear
def main():
 ap=argparse.ArgumentParser();ap.add_argument('repo',type=Path);ap.add_argument('--output',type=Path,default=Path('/tmp/epoch-2adic-v398.json'));args=ap.parse_args()
 files=sorted((args.repo/'data/schemes_paper').glob('*-q.txt'));rows=[];hits=[]
 for path in files:
  rec={'file':path.name,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'modes':[]}
  try:M=parse(path);dims=tuple(len(x[0]) for x in M);T=exact_target(M);tb=target_bits(T,dims)
  except Exception as e:rec['status']='parse_or_target_failure';rec['error']=str(e);rows.append(rec);continue
  eligible=0
  for mode in range(3):
   ok=True;half=False;scaled=[]
   for m,A in enumerate(M):
    B=[]
    for row in A:
     out=[]
     for x in row:
      y=2*x if m==mode else x
      if y.denominator!=1:ok=False
      if m==mode and x.denominator==2:half=True
      out.append(int(y) if y.denominator==1 else 0)
     B.append(out)
    scaled.append(B)
   if not(ok and half):continue
   eligible+=1;points=tuple((bits(scaled[0][q]),bits(scaled[1][q]),bits(scaled[2][q])) for q in range(len(M[0])))
   base=0
   for p in points:base^=ten(*p,dims)
   rank,D=tangent(points,dims,tb);entry={'mode':mode,'tangent_rank':rank,'constant_zero':base==0,'hit':D is not None}
   if D is not None:
    b,l=dual(points,D,dims);entry['verified']=b==0 and l==tb;entry['points']=points;entry['derivatives']=D
    if entry['verified']:hits.append({'file':path.name,'mode':mode,'rank':len(points),'dims':dims})
   rec['modes'].append(entry)
  rec['status']='evaluated' if eligible else 'ineligible';rec['dims']=dims;rec['rank']=len(M[0]);rows.append(rec)
 result={'status':'PASS','commit':'9eeb17f487f14103d7128cf290ae61535d8983b1','files':len(files),'evaluated_modes':sum(len(r.get('modes',[])) for r in rows),'hits':hits,'records':rows}
 args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps({k:result[k] for k in ('status','files','evaluated_modes','hits')},indent=2))
if __name__=='__main__':main()
