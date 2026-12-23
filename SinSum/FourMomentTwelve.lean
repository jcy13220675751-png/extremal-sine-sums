module

public import SinSum.FourPortionBlocks
public import SinSum.FourNegativeLists

@[expose] public section

namespace SinSum.FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

def table6 : Rows := proposedMoment4% 6

theorem neg6_eq_table : neg6 =
    (table6.filter (fun r => r.2 < 0 && mixed r.1)).map Prod.fst := by
  apply eq_of_beq
  decide +kernel

theorem exceptional_table_line :
    portion (sameLine (-1,-1,-1,1)) table6 = 33523392 := by
  unfold table6
  rw [portion_flatten]
  decide +kernel

end SinSum.FourFinite
