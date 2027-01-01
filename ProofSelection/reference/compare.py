import io, csv, contextlib
from collections import Counter
with contextlib.redirect_stdout(io.StringIO()):
 from audit import a,b,c,d,e,T,sep,fmt,diff,names
def best(bad):
 masks=sorted(range(4096),key=int.bit_count)
 return next(m for m in masks if all(m&k for k in bad))
def run(w,target):
 base=diff(target)
 delta={diff(x)^base for x in w if not sep(x)}
 minimal=[]
 for k in sorted(delta,key=lambda k:(k.bit_count(),k)):
  if all(k&m!=m for m in minimal):minimal.append(k)
 assert all(any(k&m==m for m in minimal) for k in delta)
 greedy=0; unexplained=delta.copy()
 while unexplained:
  i=max(range(12),key=lambda i:sum(bool(k&(1<<i)) for k in unexplained))
  greedy|=1<<i
  unexplained={k for k in unexplained if k&greedy==0}
 opt=best(minimal)
 sizes=[]
 for d0 in range(1,4):
  m=best([k for k in minimal if k.bit_count()<=d0])
  sizes.append((m.bit_count(),all(k&m for k in delta)))
 return [fmt(target),len(delta),max(k.bit_count() for k in minimal),*(int(y) for pair in sizes for y in pair),greedy.bit_count(),opt.bit_count(),names(opt)]
with open('experiments.csv','w',newline='') as fh:
 writer=csv.writer(fh);writer.writerow(['model','panel','bad','depth','single_n','single_safe','double_n','double_safe','triple_n','triple_safe','greedy_n','opt_n','example'])
 for name,(worlds,bad,cores) in zip(['free','legal','pairs','pairs223','legal223'],[a,b,c,d,e]):
  trials=[run(worlds,t) for t in worlds if sep(t)]
  writer.writerows([name]+r for r in trials)
  print(name,len(trials),'depth',Counter(r[2] for r in trials),'passed',*[sum(r[i] for r in trials) for i in (4,6,8)],'greedy',Counter(r[9] for r in trials),'best',Counter(r[10] for r in trials))
  print('T',next(r for r in trials if r[0]==fmt(T)), 'exact recovery',best([diff(x) for x in worlds if x!=T]).bit_count())
