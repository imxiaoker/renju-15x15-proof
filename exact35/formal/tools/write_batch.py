"""Partition the oriented rows for native_decide. The obligations stay in Lean."""
import hashlib,json,math
from pathlib import Path
root=Path(__file__).resolve().parents[1]
out=root/'Lower/Batch'
out.mkdir(exist_ok=True)
table=json.loads((root/'data/batch/entries.json').read_bytes())
def save(where,text):
    if not where.exists() or where.read_text(encoding='utf8')!=text:where.write_text(text,encoding='utf8')
n=math.ceil(len(table)/3)
groups=[[] for _ in range(n)]
loads=[0]*n
for r in sorted(table,key=lambda a:-a["size"]):
    data=(root/'data/batch'/r['path']).read_bytes()
    assert len(data)==r["size"] and hashlib.sha256(data).hexdigest()==r["sha"]
    i=min(range(n),key=lambda k:loads[k])
    groups[i].append(r)
    loads[i]+=r["size"]
for i,grp in enumerate(groups):
    src='import Lower.Rows\nnamespace Renju.Lower.Batch'+f'{i:02d}'+'\nopen Rows\n\n'
    src+='def table : List Row := [\n'+',\n'.join(f'  (({r["b"]},{r["e"]}),book% "data/batch/{r["path"]}")' for r in grp)+']\n'
    src+="""
set_option maxHeartbeats 0 in
theorem checked : table.all run = true := by native_decide

def keys := table.map Prod.fst
theorem verified : AllSolved keys := all_sound checked
"""
    src+=f'\nend Renju.Lower.Batch{i:02d}\n'
    save(out/f'B{i:02d}.lean',src)
src='\n'.join(f'import Lower.Batch.B{i:02d}' for i in range(n))+'\nimport Lower.Median\n'
src+="""
namespace Renju.Lower
open Rows

theorem medianSolved : AllSolved [(103,148)] := by
  intro x hx
  have z : x = (103,148) := by simpa using hx
  subst x
  have hb : valid (103,148) = true := by native_decide
  simp only [valid,Bool.and_eq_true] at hb
  exact ⟨free_iff.mp hb.1,free_iff.mp hb.2,Median.through33⟩

def doneKeys : List Key :=
  """
src+=' ++ (\n  '.join([f'Batch{i:02d}.keys' for i in range(n)]+['[(103,148)]'])+')'*n+'\n\n'
src+='theorem done : AllSolved doneKeys :=\n  '
term='medianSolved'
for i in reversed(range(n)):term=f'Rows.append Batch{i:02d}.verified (\n    {term})'
src+=term+'\n\n'
src+=f'theorem keyCount : doneKeys.length = {len(table)+1} ∧ doneKeys.Nodup := by native_decide\n'
src+="""
theorem lowerFromRemaining
    (todo : ∀ b, Vacant B2 W2 b → ∀ e, Vacant (B4 b) (W4 b) e →
      (b,e) ∉ doneKeys → Holds 14 (B6 b e) (W6 b e))
    {d : Nat} (hd : d < 35) : ¬ Game.WinWithin d .black 0 0 :=
  lowerFromSix (Rows.remaining done todo) hd

end Renju.Lower
"""
save(root/'Lower/Completed.lean',src)
print('rows',len(table),'groups',n,'bytes range',min(loads),max(loads))
