import Canon.Topology.Knot.ColoredJones


namespace ColoredJones

theorem quarterPow_add {q : ℂ} (hq : q ≠ 0) (a b : ℤ) :
    quarterPow q (a + b) = quarterPow q a * quarterPow q b := by
  rw [quarterPow, quarterPow, quarterPow, ← Complex.cpow_add _ _ hq]
  congr 1
  push_cast
  ring

theorem quarterPow_four_mul (q : ℂ) (k : ℤ) : quarterPow q (4 * k) = q ^ k := by
  rw [quarterPow, ← Complex.cpow_intCast]
  congr 1
  push_cast
  ring

theorem quarterPow_neg (q : ℂ) (e : ℤ) : quarterPow q (-e) = (quarterPow q e)⁻¹ := by
  rw [quarterPow, quarterPow, ← Complex.cpow_neg]
  congr 1
  push_cast
  ring

theorem quarterPow_two (q : ℂ) : quarterPow q 2 = q ^ (1 / 2 : ℂ) := by
  rw [quarterPow]
  norm_num

theorem quantumBracket_eq_zpow_sub (q : ℂ) (m : ℤ) :
    quantumBracket q m = quarterPow q 2 ^ m - quarterPow q 2 ^ (-m) := by
  rw [quantumBracket, quarterPow, quarterPow, quarterPow, ← Complex.cpow_int_mul,
    ← Complex.cpow_int_mul]
  congr 2 <;> push_cast <;> ring

theorem quantumBracket_eq_sqrt_zpow_sub (q : ℂ) (m : ℤ) :
    quantumBracket q m = (q ^ (1 / 2 : ℂ)) ^ m - (q ^ (1 / 2 : ℂ)) ^ (-m) := by
  rw [quantumBracket_eq_zpow_sub, quarterPow_two]

end ColoredJones
