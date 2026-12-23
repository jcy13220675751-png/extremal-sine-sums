module

public import SinSum.FourFinite

@[expose] public section

namespace SinSum.FourFinite

private theorem portion_append (p : Quad → Bool) (xs ys : Rows) :
    portion p (xs ++ ys) = portion p xs + portion p ys := by
  unfold portion
  induction xs with
  | nil => simp [evalRows]
  | cons r xs ih =>
    rcases r with ⟨h,v⟩
    simp [evalRows,ih,add_assoc]

/-- Sum the contributions of bounded row blocks before summing the blocks. -/
theorem portion_flatten (p : Quad → Bool) (bs : List Rows) :
    portion p bs.flatten = (bs.map (portion p)).sum := by
  induction bs with
  | nil => rfl
  | cons t bs ih => simp [portion_append,ih]

end SinSum.FourFinite
