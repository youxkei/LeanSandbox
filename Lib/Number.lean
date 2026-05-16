import Mathlib

set_option pp.coercions.types true

theorem my_irrational_sqrt_two : Irrational (Real.sqrt 2) := by
  unfold Irrational
  rw [Set.mem_range]
  rintro ⟨q, hq⟩
  have hq_sq := congrArg (· ^ 2) hq
  simp only at hq_sq
  rw [Real.sq_sqrt (by positivity)] at hq_sq
  norm_cast at hq_sq
  rw [← Rat.num_div_den q] at hq_sq
  field_simp at hq_sq
  norm_cast at hq_sq
  push_cast at hq_sq
  have hpownum_div2 := hq_sq.symm ▸ dvd_mul_left (2: ℤ) ((q.den: ℤ)^2)
  have hnum_div2 := Int.prime_two.dvd_of_dvd_pow hpownum_div2
  have ⟨k, hk⟩ := hnum_div2
  rw [hk] at hq_sq
  ring_nf at hq_sq
  rw [show k^2 * 4 = (k^2 * 2) * 2 by ring] at hq_sq
  replace hq_sq := mul_right_cancel₀ (show (2: ℤ) ≠ 0 by norm_num) hq_sq
  have hpowden_div2 := hq_sq ▸ dvd_mul_left 2 (k^2)
  have hden_div2 := Int.prime_two.dvd_of_dvd_pow hpowden_div2
  norm_cast at hden_div2
  rw [← Int.natAbs_dvd_natAbs] at hnum_div2
  simp at hnum_div2
  have h2eq1 := Nat.eq_one_of_dvd_coprimes q.reduced hnum_div2 hden_div2
  exact absurd h2eq1 (by norm_num)
