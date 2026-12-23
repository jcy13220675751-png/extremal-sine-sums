module

public import SinSum.Two
public import SinSum.Four
public import SinSum.NumericalValues

@[expose] public section

namespace SinSum

theorem M_three_decimal :
    (1947116658104:ℝ)/10^12 < M 3 ∧ M 3 < (1947116658105:ℝ)/10^12 := by
  rw [M_three]
  exact triple_peak_decimal

theorem M_four_decimal :
    (2392265784414:ℝ)/10^12 < M 4 ∧ M 4 < (2392265784415:ℝ)/10^12 := by
  rw [M_four]
  exact quadruple_peak_decimal

end SinSum
