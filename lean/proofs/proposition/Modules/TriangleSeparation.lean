import TriangleInterior

namespace GridDimensions

theorem barycentricWeight_segment (a b c p q : Pt45) {u v : ℝ} (huv : u+v=1) (i : Fin 3) :
    barycentricWeights a b c (u • p + v • q) i =
      u * barycentricWeights a b c p i + v * barycentricWeights a b c q i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · change orientation b c _ / orientation a b c =
      u * (orientation b c p / orientation a b c) + v * (orientation b c q / orientation a b c)
    rw [orientation_segment huv rfl]
    ring
  · change orientation c a _ / orientation a b c =
      u * (orientation c a p / orientation a b c) + v * (orientation c a q / orientation a b c)
    rw [orientation_segment huv rfl]
    ring
  · change orientation a b _ / orientation a b c =
      u * (orientation a b p / orientation a b c) + v * (orientation a b q / orientation a b c)
    rw [orientation_segment huv rfl]
    ring

theorem barycentric_rep {a b c p : Pt45} (h : orientation a b c ≠ 0) :
    ∑ i : Fin 3, barycentricWeights a b c p i • (![a,b,c] : Fin 3 → Pt45) i = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext d
  change (∑ i : Fin 3, barycentricWeights a b c p i • (![a,b,c] : Fin 3 → Pt45) i) d = p d
  rw [Fin.sum_univ_three, PiLp.add_apply, PiLp.add_apply]
  have H := barycentricCoords a b c p h d
  rw [Fin.sum_univ_three] at H
  exact H

theorem on_some_side_of_zero {a b c p : Pt45} (h : orientation a b c ≠ 0)
    (hp : ∀ i, 0 ≤ barycentricWeights a b c p i) (hz : ∃ i, barycentricWeights a b c p i = 0) :
    p ∈ segment ℝ a b ∨ p ∈ segment ℝ b c ∨ p ∈ segment ℝ c a := by
  let w := barycentricWeights a b c p
  have hs := sum_barycentricWeights a b c p h
  change ∑ i : Fin 3, w i = 1 at hs
  rw [Fin.sum_univ_three] at hs
  have he := barycentric_rep (p := p) h
  change ∑ i : Fin 3, w i • (![a,b,c] : Fin 3 → Pt45) i = p at he
  rw [Fin.sum_univ_three] at he
  change w 0 • a + w 1 • b + w 2 • c = p at he
  obtain ⟨i,hi⟩ := hz
  change w i = 0 at hi
  have hg : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hg with rfl | rfl | rfl
  · right
    left
    refine ⟨w 1,w 2,hp 1,hp 2,?_,?_⟩
    · simpa [hi] using hs
    · simpa [hi] using he
  · right
    right
    refine ⟨w 2,w 0,hp 2,hp 0,?_,?_⟩
    · rw [add_comm]
      simpa [hi] using hs
    · rw [add_comm]
      simpa [hi] using he
  · left
    refine ⟨w 0,w 1,hp 0,hp 1,?_,?_⟩
    · simpa [hi] using hs
    · simpa [hi] using he

theorem interior_exit {a b c p q : Pt45} (h : orientation a b c ≠ 0)
    (hp : StrictInterior a b c p) (hq : ¬ StrictInterior a b c q) :
    ∃ z ∈ segment ℝ p q, z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c ∨ z ∈ segment ℝ c a := by
  classical
  let w := barycentricWeights a b c p
  let v := barycentricWeights a b c q
  let I := (Finset.univ : Finset (Fin 3)).filter fun i => v i ≤ 0
  have hI : I.Nonempty := by
    by_contra! hn
    apply hq
    intro i
    apply lt_of_not_ge
    intro hi
    have hm : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [hn] at hm
    exact Finset.notMem_empty _ hm
  let exit (i : Fin 3) := w i / (w i - v i)
  obtain ⟨j,hj,hjmin⟩ := Finset.exists_min_image I exit hI
  have hvj := (Finset.mem_filter.mp hj).2
  let t := exit j
  have hdiff (i : Fin 3) (hi : v i ≤ 0) : 0 < w i - v i := sub_pos.mpr (hi.trans_lt (hp i))
  have ht₀ : 0 ≤ t := div_nonneg (hp j).le (hdiff j hvj).le
  have ht₁ : t ≤ 1 := (div_le_one (hdiff j hvj)).mpr (by linarith only [hvj])
  let z := (1-t) • p + t • q
  refine ⟨z, ⟨1-t,t, by linarith, ht₀, by ring, rfl⟩, ?_⟩
  apply on_some_side_of_zero h
  · intro i
    rw [show z = (1-t) • p + t • q from rfl, barycentricWeight_segment _ _ _ _ _ (by ring)]
    change 0 ≤ (1-t) * w i + t * v i
    by_cases hi : v i ≤ 0
    · have ht' : t ≤ exit i := hjmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      have he := (le_div_iff₀ (hdiff i hi)).mp ht'
      nlinarith only [he]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hp i).le)
        (mul_nonneg ht₀ (lt_of_not_ge hi).le)
  · refine ⟨j,?_⟩
    rw [show z = (1-t) • p + t • q from rfl, barycentricWeight_segment _ _ _ _ _ (by ring)]
    change (1-t) * w j + t * v j = 0
    have hh : t * (w j - v j) = w j := (div_mul_cancel₀ _ (hdiff j hvj).ne')
    linarith only [hh]

theorem orientation_relation (p q r s : Pt45) :
    orientation p q s - orientation p q r = orientation r s p - orientation r s q := by
  unfold orientation
  ring

/-- If each segment crosses the line through the other segment, their
    interpolated points agree. -/
theorem intersect_of_opposite_sides {p q r s : Pt45}
    (h₁ : orientation p q r * orientation p q s < 0)
    (h₂ : orientation r s p * orientation r s q < 0) :
    (segment ℝ p q ∩ segment ℝ r s).Nonempty := by
  let a := orientation p q r
  let b := orientation p q s
  let c := orientation r s p
  let d := orientation r s q
  have he : b - a = c - d := orientation_relation p q r s
  change a * b < 0 at h₁
  change c * d < 0 at h₂
  have hz : b - a ≠ 0 := by
    rcases mul_neg_iff.mp h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> linarith
  have weights {x y : ℝ} (h : x * y < 0) : 0 ≤ y / (y-x) ∧ 0 ≤ -x / (y-x) := by
    rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨div_nonneg_iff.mpr (Or.inr ⟨hy.le, sub_nonpos.mpr (hy.le.trans hx.le)⟩),
        div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr hx.le, sub_nonpos.mpr (hy.le.trans hx.le)⟩)⟩
    · exact ⟨div_nonneg hy.le (by linarith), div_nonneg (by linarith) (by linarith)⟩
  have hw₁ := weights h₁
  have hw₂ := weights (mul_comm c d ▸ h₂ : d*c<0)
  rw [← he] at hw₂
  have hab : b / (b-a) + -a / (b-a) = 1 := by rw [← add_div]; field_simp; ring
  have hcd : c / (b-a) + -d / (b-a) = 1 := by
    rw [← add_div, he]
    have hz' : c-d ≠ 0 := he ▸ hz
    field_simp
    ring
  let x := (c / (b-a)) • q + (-d / (b-a)) • p
  refine ⟨x, ⟨-d/(b-a), c/(b-a), hw₂.2, hw₂.1, (by rwa [add_comm]), by dsimp [x]; abel⟩,
    ⟨b/(b-a), -a/(b-a), hw₁.1, hw₁.2, hab, ?_⟩⟩
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  change b / (b-a) * r i + (-a / (b-a)) * s i =
    c / (b-a) * q i + (-d / (b-a)) * p i
  field_simp
  fin_cases i <;> dsimp [a,b,c,d,orientation] <;> ring

theorem same_side_of_disjoint {p q r s : Pt45}
    (hpqr : orientation p q r ≠ 0) (hpqs : orientation p q s ≠ 0)
    (hrsp : orientation r s p ≠ 0) (hrsq : orientation r s q ≠ 0)
    (h : IsEmpty ↑(segment ℝ p q ∩ segment ℝ r s)) :
    0 < orientation p q r * orientation p q s ∨
      0 < orientation r s p * orientation r s q := by
  by_contra! hn
  have h₁ := lt_of_le_of_ne hn.1 (mul_ne_zero hpqr hpqs)
  have h₂ := lt_of_le_of_ne hn.2 (mul_ne_zero hrsp hrsq)
  obtain ⟨x,hx⟩ := intersect_of_opposite_sides h₁ h₂
  exact h.false ⟨x,hx⟩

end GridDimensions
