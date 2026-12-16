import TriangleGeometry

namespace GridDimensions

theorem orientation_cycle (p q r : Pt45) :
    orientation q r p = orientation p q r := by
  unfold orientation
  ring

theorem orientation_sum (a b c p : Pt45) :
    orientation b c p + orientation c a p + orientation a b p = orientation a b c := by
  unfold orientation
  ring

noncomputable def barycentricWeights (a b c p : Pt45) : Fin 3 → ℝ :=
  ![orientation b c p / orientation a b c,
    orientation c a p / orientation a b c,
    orientation a b p / orientation a b c]

theorem sum_barycentricWeights (a b c p : Pt45) (h : orientation a b c ≠ 0) :
    ∑ i, barycentricWeights a b c p i = 1 := by
  rw [Fin.sum_univ_three]
  change orientation b c p / orientation a b c + orientation c a p / orientation a b c +
    orientation a b p / orientation a b c = 1
  rw [← add_div, ← add_div, orientation_sum, div_self h]

theorem barycentricCoords (a b c p : Pt45) (h : orientation a b c ≠ 0) (d : Fin 2) :
    ∑ i : Fin 3, barycentricWeights a b c p i * (![a,b,c] : Fin 3 → Pt45) i d = p d := by
  rw [Fin.sum_univ_three]
  change orientation b c p / orientation a b c * a d +
    orientation c a p / orientation a b c * b d +
    orientation a b p / orientation a b c * c d = p d
  have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  rcases hd with hd | hd <;> subst d <;> field_simp <;> unfold orientation <;> ring

def StrictInterior (a b c p : Pt45) : Prop :=
  ∀ i, 0 < barycentricWeights a b c p i

theorem interior_between_min_max {a b c p : Pt45} (h : orientation a b c ≠ 0)
    (hp : StrictInterior a b c p) (d : Fin 2) :
    min (a d) (min (b d) (c d)) < p d ∧ p d < max (a d) (max (b d) (c d)) := by
  let v : Fin 3 → Pt45 := ![a,b,c]
  let w := barycentricWeights a b c p
  let l := min (a d) (min (b d) (c d))
  let u := max (a d) (max (b d) (c d))
  have hls (i : Fin 3) : l ≤ v i d := by
    fin_cases i <;> simp [v, l, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)]
  have hus (i : Fin 3) : v i d ≤ u := by
    fin_cases i <;> simp [v, u, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)]
  have hdiverse (y : ℝ) : ∃ i, v i d ≠ y := by
    by_contra! hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    change a d = y at h0
    change b d = y at h1
    change c d = y at h2
    apply h
    unfold orientation
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    rcases hd with hd | hd <;> subst d <;> simp [h0, h1, h2]
  have hsum : ∑ i, w i = 1 := sum_barycentricWeights a b c p h
  have hx : ∑ i : Fin 3, w i * v i d = p d := barycentricCoords a b c p h d
  constructor
  · obtain ⟨i,hi⟩ := hdiverse l
    have hpos : 0 < ∑ j : Fin 3, w j * (v j d-l) :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (hls j)))
        ⟨i,Finset.mem_univ _,mul_pos (hp i) (sub_pos.mpr (lt_of_le_of_ne (hls i) hi.symm))⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hx, one_mul] at hpos
    exact sub_pos.mp hpos
  · obtain ⟨i,hi⟩ := hdiverse u
    have hpos : 0 < ∑ j : Fin 3, w j * (u-v j d) :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (hus j)))
        ⟨i,Finset.mem_univ _,mul_pos (hp i) (sub_pos.mpr (lt_of_le_of_ne (hus i) hi))⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hx, one_mul] at hpos
    exact sub_pos.mp hpos

end GridDimensions
