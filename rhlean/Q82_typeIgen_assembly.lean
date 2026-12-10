import Mathlib
/-! Q82: d-count and final assembly for lem:typeIgen (v1.68 constants). -/

/-- the number of integers in (D, 2D] is ⌊2D⌋ − ⌊D⌋ ≤ D + 1 ≤ 2D for D ≥ 1 -/
theorem dcount (D : ℝ) (hD : 1 ≤ D) :
    ((Int.floor (2*D) - Int.floor D : ℤ) : ℝ) ≤ 2 * D := by
  have h1 : ((Int.floor (2*D) : ℤ) : ℝ) ≤ 2*D := Int.floor_le _
  have h2 : D < ((Int.floor D : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  push_cast
  linarith

theorem card_Ioc_dyadic (D : ℝ) (hD : 1 ≤ D) :
    (((Finset.Ioc (Int.floor D) (Int.floor (2*D))).card : ℕ) : ℝ) ≤ 2 * D := by
  rw [Int.card_Ioc]
  have hle : Int.floor D ≤ Int.floor (2*D) := Int.floor_mono (by linarith)
  have : ((Int.toNat (Int.floor (2*D) - Int.floor D) : ℕ) : ℝ)
      = ((Int.floor (2*D) - Int.floor D : ℤ) : ℝ) := by
    rw [show ((Int.toNat (Int.floor (2*D) - Int.floor D) : ℕ) : ℝ)
        = (((Int.toNat (Int.floor (2*D) - Int.floor D) : ℕ) : ℤ) : ℝ) by norm_cast]
    rw [Int.toNat_of_nonneg (by omega)]
  rw [this]; exact dcount D hD

/-- assembly: count ≤ 2D, per-d bound 50L/Y² + 440 L^{-1/2}, Y = X/(DL) ⇒ total ≤ 100 X Y^{-3} + 880 D L^{-1/2} -/
theorem typeIgen_assembly (X D L Y n s : ℝ) (hD : 0 < D) (hL : 0 < L) (hY : 0 < Y)
    (hYdef : Y = X / (D*L)) (hn : n ≤ 2*D) (hn0 : 0 ≤ n)
    (hs : s ≤ n * (50 * L / Y^2 + 440 / Real.sqrt L)) :
    s ≤ 100 * X / Y^3 + 880 * D / Real.sqrt L := by
  have hX : X = Y * D * L := by rw [hYdef]; field_simp
  have hpos : 0 ≤ 50 * L / Y^2 + 440 / Real.sqrt L := by positivity
  have h1 : s ≤ 2*D * (50 * L / Y^2 + 440 / Real.sqrt L) :=
    le_trans hs (mul_le_mul_of_nonneg_right hn hpos)
  have h2 : 2*D*(50*L/Y^2) = 100 * X / Y^3 := by
    rw [hX]; field_simp; ring
  have h3 : 2*D*(440/Real.sqrt L) = 880 * D / Real.sqrt L := by ring
  nlinarith [h1, h2, h3]

#print axioms card_Ioc_dyadic
#print axioms typeIgen_assembly
