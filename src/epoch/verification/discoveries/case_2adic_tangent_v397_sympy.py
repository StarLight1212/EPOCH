#!/usr/bin/env python3
"""Independent symbolic expansion of the two frozen 2-adic tangent transfers."""
from __future__ import annotations
import json
from pathlib import Path
import sympy as sp
SS_P=((0,6,8),(3,3,15),(0,2,12),(3,3,15),(0,5,10));SS_D=((6,0,0),(1,1,1),(5,0,0),(0,0,0),(2,0,0))
KG_P=((7,227,190),(7,417,251),(5,251,109),(0,23,12),(5,425,227),(7,417,69),(2,480,256),(7,322,190),(5,338,227),(2,32,312),(5,251,142),(2,448,312),(2,480,56),(0,47,44))
KG_D=((1,35,62),(1,33,59),(1,59,14),(1,0,0),(0,18,35),(0,0,0),(4,164,63),(0,0,0),(1,0,0),(2,128,71),(0,0,0),(4,0,0),(0,0,0),(1,0,0))
def bit(v,i):return (v>>i)&1
def check(P,D,dims,support):
 e=sp.symbols('e');na,nb,nc=dims
 for i in range(na):
  for j in range(nb):
   for k in range(nc):
    x=sum((bit(p[0],i)+e*bit(d[0],i))*(bit(p[1],j)+e*bit(d[1],j))*(bit(p[2],k)+e*bit(d[2],k)) for p,d in zip(P,D));q=sp.Poly(sp.expand(x),e,modulus=2)
    if int(q.coeff_monomial(1))%2 or int(q.coeff_monomial(e))%2!=int((i,j,k)in support):raise AssertionError((i,j,k,q))
 return na*nb*nc
def main():
 ss={(0,0,0),(1,1,0),(0,1,1),(1,2,1),(1,0,2),(2,1,2),(1,1,3),(2,2,3)}
 kg=set();pos=((0,1),(0,2),(1,2))
 for a,(r,c) in enumerate(pos):
  for b in range(9):
   br,bc=divmod(b,3)
   for row,inner in ((r,c),(c,r)):
    if inner==br:kg.add((a,b,row*3+bc))
 receipt={"status":"PASS","ss_coordinates":check(SS_P,SS_D,(3,3,4),ss),"kg_coordinates":check(KG_P,KG_D,(3,9,9),kg)}
 Path('/tmp/epoch-algorithm-2adic-tangent-v397-sympy-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
