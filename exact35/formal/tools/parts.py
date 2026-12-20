"""Split the ply-13 test by Black's third move. Lean proves that the split covers it."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]/'Lower'
for i in range(16):
    text=f'''import Lower.FourthTurn

namespace Renju.Lower

set_option maxHeartbeats 0 in
theorem part{i:02d} : partition {i} = true := by native_decide

end Renju.Lower'''
    p=root/f'Part{i:02d}.lean'
    if not p.exists() or p.read_text(encoding='utf8').strip()!=text:
        p.write_text(text+'\n', encoding='utf8')
s='\n'.join(f'import Lower.Part{i:02d}' for i in range(16))
s+="""

namespace Renju.Lower

theorem thirteenChecked : AfterSix 4 := by
  apply partition_sound
  intro i hi
  have cases : """+' ∨ '.join(f'i = {i}' for i in range(16))+' := by omega\n'
s+='  rcases cases with '+'|'.join('rfl' for _ in range(16))+'\n'
s+=''.join(f'  · exact part{i:02d}\n' for i in range(16))
s+="""
theorem throughThirteen : Holds 6 B2 W2 := openings thirteenChecked

theorem lowerFifteen {d : Nat} (hd : d < 15) : ¬ Game.WinWithin d .black 0 0 :=
  fromOpening throughThirteen (by omega)

end Renju.Lower
"""
(root/'Thirteen.lean').write_text(s,encoding='utf8')
