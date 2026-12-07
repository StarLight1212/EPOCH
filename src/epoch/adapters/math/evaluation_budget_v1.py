"""Count every dispatched evaluation, including exceptions; reserve final replay."""
import copy
import threading

class EvaluationBudgetExhausted(RuntimeError):
    pass

class EvaluationBudget:
    def __init__(self, total, terminal_reserve=2):
        if type(total) is not int or type(terminal_reserve) is not int or not 0 < terminal_reserve < total:
            raise ValueError('invalid evaluation budget')
        self.total=total;self.reserve=terminal_reserve;self.records=[];self.lock=threading.Lock()

    def execute(self, function, *, terminal=False):
        with self.lock:
            used=sum(r['terminal']==terminal for r in self.records)
            ceiling=self.reserve if terminal else self.total-self.reserve
            if used>=ceiling:raise EvaluationBudgetExhausted('registered evaluation dispatch budget exhausted')
            record={'ordinal':len(self.records)+1,'terminal':terminal,'status':'in_progress'}
            self.records.append(record)
        try:
            value=function()
        except BaseException as error:
            with self.lock:record.update(status='failed',error_class=type(error).__name__)
            raise
        else:
            with self.lock:record['status']='returned'
            return value

    def snapshot(self):
        with self.lock:
            return {'total_cap':self.total,'terminal_reserve':self.reserve,'dispatched':len(self.records),
                    'search_dispatched':sum(not r['terminal'] for r in self.records),
                    'terminal_dispatched':sum(r['terminal'] for r in self.records),
                    'all_dispatched_evaluations_closed':all(r['status']!='in_progress' for r in self.records),
                    'records':copy.deepcopy(self.records)}
