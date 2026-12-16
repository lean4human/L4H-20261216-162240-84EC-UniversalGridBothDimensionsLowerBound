import TriangleDrawing

namespace GridDimensions

theorem weight_first (a b c p : Pt45) :
    barycentricWeights a b c p 0 = orientation b c p / orientation a b c := rfl

theorem weight_second (a b c p : Pt45) :
    barycentricWeights a b c p 1 = orientation c a p / orientation a b c := rfl

theorem weight_third (a b c p : Pt45) :
    barycentricWeights a b c p 2 = orientation a b p / orientation a b c := rfl

theorem weight_cycle (a b c p : Pt45) :
    barycentricWeights b c a p 0 = barycentricWeights a b c p 1 ∧
      barycentricWeights b c a p 1 = barycentricWeights a b c p 2 ∧
      barycentricWeights b c a p 2 = barycentricWeights a b c p 0 := by
  simp [weight_first, weight_second, weight_third, orientation_cycle a b c]

theorem interior_iff_three (a b c p : Pt45) :
    StrictInterior a b c p ↔ 0 < barycentricWeights a b c p 0 ∧
      0 < barycentricWeights a b c p 1 ∧ 0 < barycentricWeights a b c p 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂

theorem interior_cycle (a b c p : Pt45) :
    StrictInterior b c a p ↔ StrictInterior a b c p := by
  obtain ⟨h₀,h₁,h₂⟩ := weight_cycle a b c p
  rw [interior_iff_three, interior_iff_three, h₀, h₁, h₂]
  tauto

theorem weight_at_first {a b c : Pt45} (h : orientation a b c ≠ 0) :
    barycentricWeights a b c a 0 = 1 ∧ barycentricWeights a b c a 1 = 0 ∧
      barycentricWeights a b c a 2 = 0 := by
  rw [weight_first, weight_second, weight_third, orientation_cycle a b c]
  refine ⟨div_self h, ?_, ?_⟩ <;> unfold orientation <;> ring

theorem one_negative_cross {a b c x : Pt45} (h : orientation a b c ≠ 0)
    (hn : barycentricWeights a b c x 0 < 0) (hp₁ : 0 < barycentricWeights a b c x 1)
    (hp₂ : 0 < barycentricWeights a b c x 2) :
    (segment ℝ a x ∩ segment ℝ b c).Nonempty := by
  let w := barycentricWeights a b c x
  let t := 1 / (1 - w 0)
  have ht : 0 ≤ t := div_nonneg (by norm_num) (by change w 0 < 0 at hn; linarith)
  have ht' : t ≤ 1 := (div_le_one (by change w 0 < 0 at hn; linarith)).mpr
    (by change w 0 < 0 at hn; linarith)
  have hmul : t * (1-w 0) = 1 := by
    exact div_mul_cancel₀ _ (by change w 0 < 0 at hn; linarith)
  let z := (1-t) • a + t • x
  let v := barycentricWeights a b c z
  have hs (i : Fin 3) : v i = (1-t) * barycentricWeights a b c a i + t*w i :=
    barycentricWeight_segment a b c a x (by ring) i
  obtain ⟨h₀,h₁,h₂⟩ := weight_at_first h
  have hz : v 0 = 0 := by rw [hs,h₀]; linarith only [hmul]
  have hpos₁ : 0 ≤ v 1 := by rw [hs,h₁,mul_zero,zero_add]; exact mul_nonneg ht hp₁.le
  have hpos₂ : 0 ≤ v 2 := by rw [hs,h₂,mul_zero,zero_add]; exact mul_nonneg ht hp₂.le
  have hsum := sum_barycentricWeights a b c z h
  change ∑ i : Fin 3, v i = 1 at hsum
  rw [Fin.sum_univ_three,hz,zero_add] at hsum
  have hrep := barycentric_rep (p := z) h
  rw [Fin.sum_univ_three] at hrep
  change v 0 • a + v 1 • b + v 2 • c = z at hrep
  rw [hz,zero_smul,zero_add] at hrep
  exact ⟨z,⟨1-t,t,by linarith,ht,by ring,rfl⟩,⟨v 1,v 2,hpos₁,hpos₂,hsum,hrep⟩⟩

theorem reverse_interior {a b c x : Pt45} (h₁ : barycentricWeights a b c x 1 < 0)
    (h₂ : barycentricWeights a b c x 2 < 0) (h₀ : 0 < barycentricWeights a b c x 0) :
    StrictInterior x b c a := by
  rw [interior_iff_three]
  simp only [weight_first, weight_second, weight_third] at h₀ h₁ h₂ ⊢
  have hc : orientation x b c = orientation b c x := (orientation_cycle x b c).symm
  have ha : orientation b c a = orientation a b c := orientation_cycle a b c
  have hcx : orientation c x a = -orientation c a x := by unfold orientation; ring
  have hbx : orientation x b a = -orientation a b x := by unfold orientation; ring
  rw [hc,ha,hcx,hbx,neg_div,neg_div]
  have normalize (u v w : ℝ) (hp : 0 < v/w) (hn : u/w < 0) : u/v < 0 := by
    rcases div_pos_iff.mp hp with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · have h := (div_lt_iff₀ hw).mp hn
      exact div_neg_of_neg_of_pos (by simpa using h) hv
    · have h := (div_lt_iff_of_neg hw).mp hn
      exact div_neg_of_pos_of_neg (by simpa using h) hv
  refine ⟨?_, neg_pos.mpr (normalize _ _ _ h₀ h₁), neg_pos.mpr (normalize _ _ _ h₀ h₂)⟩
  rw [← inv_div]
  exact inv_pos.mpr h₀

theorem weight_composition {a b c x y : Pt45} (h : orientation x b c ≠ 0) :
    barycentricWeights a b c y 0 =
      barycentricWeights x b c y 0 * barycentricWeights a b c x 0 := by
  let w := barycentricWeights x b c y
  have hm : w 0 + w 1 + w 2 = 1 := by
    have hh := sum_barycentricWeights x b c y h
    rw [Fin.sum_univ_three] at hh
    exact hh
  have hc (d : Fin 2) : w 0 * x d + w 1 * b d + w 2 * c d = y d := by
    have hh := barycentricCoords x b c y h d
    rw [Fin.sum_univ_three] at hh
    exact hh
  have hz : orientation b c y = w 0 * orientation b c x := by
    unfold orientation
    rw [← hc 0, ← hc 1]
    linear_combination ((c 0-b 0)*b 1-(c 1-b 1)*b 0) * hm
  change orientation b c y / orientation a b c = w 0 * (orientation b c x / orientation a b c)
  rw [hz, mul_div_assoc]

theorem one_negative_forbidden {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c x : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hxb : x ≠ b) (hxc : x ≠ c)
    (hn : barycentricWeights (p a) (p b) (p c) (p x) 0 < 0)
    (hp₁ : 0 < barycentricWeights (p a) (p b) (p c) (p x) 1)
    (hp₂ : 0 < barycentricWeights (p a) (p b) (p c) (p x) 2) : False := by
  obtain ⟨z,hz⟩ := one_negative_cross (triangle_nondegenerate h hab hbc hca) hn hp₁ hp₂
  exact (no_disjoint_crossing h hax hbc hab.ne hca.ne.symm hxb hxc).false ⟨z,hz⟩

theorem outside_weights {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c x : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hcx : G.Adj c x)
    (hx : ¬ StrictInterior (p a) (p b) (p c) (p x)) :
    let w := barycentricWeights (p a) (p b) (p c) (p x)
    (0 < w 0 ∧ w 1 < 0 ∧ w 2 < 0) ∨
    (0 < w 1 ∧ w 2 < 0 ∧ w 0 < 0) ∨
    (0 < w 2 ∧ w 0 < 0 ∧ w 1 < 0) := by
  let w := barycentricWeights (p a) (p b) (p c) (p x)
  have hd := triangle_nondegenerate h hab hbc hca
  have hz₀ : w 0 ≠ 0 := div_ne_zero (triangle_nondegenerate h hbc hcx hbx.symm) hd
  have hz₁ : w 1 ≠ 0 := div_ne_zero (triangle_nondegenerate h hca hax hcx.symm) hd
  have hz₂ : w 2 ≠ 0 := div_ne_zero (triangle_nondegenerate h hab hbx hax.symm) hd
  have hsum : w 0 + w 1 + w 2 = 1 := by
    have hh := sum_barycentricWeights (p a) (p b) (p c) (p x) hd
    rw [Fin.sum_univ_three] at hh
    exact hh
  have hf₀ (h₀ : w 0 < 0) (h₁ : 0 < w 1) (h₂ : 0 < w 2) : False :=
    one_negative_forbidden h hab hbc hca hax hbx.ne.symm hcx.ne.symm h₀ h₁ h₂
  obtain ⟨h₀,h₁,h₂⟩ := weight_cycle (p a) (p b) (p c) (p x)
  obtain ⟨g₀,g₁,g₂⟩ := weight_cycle (p b) (p c) (p a) (p x)
  have hf₁ (hh₀ : 0 < w 0) (hh₁ : w 1 < 0) (hh₂ : 0 < w 2) : False :=
    one_negative_forbidden h hbc hca hab hbx hcx.ne.symm hax.ne.symm
      (h₀.symm ▸ hh₁) (h₁.symm ▸ hh₂) (h₂.symm ▸ hh₀)
  have hf₂ (hh₀ : 0 < w 0) (hh₁ : 0 < w 1) (hh₂ : w 2 < 0) : False :=
    one_negative_forbidden h hca hab hbc hcx hax.ne.symm hbx.ne.symm
      ((g₀.trans h₁).symm ▸ hh₂) ((g₁.trans h₂).symm ▸ hh₀) ((g₂.trans h₀).symm ▸ hh₁)
  have hp (hh₀ : 0 < w 0) (hh₁ : 0 < w 1) (hh₂ : 0 < w 2) : False :=
    hx ((interior_iff_three _ _ _ _).mpr ⟨hh₀,hh₁,hh₂⟩)
  rcases lt_or_gt_of_ne hz₀ with ha | ha <;> rcases lt_or_gt_of_ne hz₁ with hb | hb <;>
    rcases lt_or_gt_of_ne hz₂ with hc | hc
  · exfalso; linarith only [ha,hb,hc,hsum]
  · exact Or.inr (Or.inr ⟨hc,ha,hb⟩)
  · exact Or.inr (Or.inl ⟨hb,hc,ha⟩)
  · exact False.elim (hf₀ ha hb hc)
  · exact Or.inl ⟨ha,hb,hc⟩
  · exact False.elim (hf₁ ha hb hc)
  · exact False.elim (hf₂ ha hb hc)
  · exact False.elim (hp ha hb hc)

theorem both_outside_forbidden {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c x y : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hcx : G.Adj c x)
    (hay : G.Adj a y) (hby : G.Adj b y) (hcy : G.Adj c y) (hxy : x ≠ y)
    (hx₀ : 0 < barycentricWeights (p a) (p b) (p c) (p x) 0)
    (hx₁ : barycentricWeights (p a) (p b) (p c) (p x) 1 < 0)
    (hx₂ : barycentricWeights (p a) (p b) (p c) (p x) 2 < 0)
    (hy : ¬ StrictInterior (p a) (p b) (p c) (p y)) : False := by
  have ha := reverse_interior hx₁ hx₂ hx₀
  have hty := edge_keeps_interior h hbx.symm hbc hcx hay
    hax.ne hab.ne hca.ne.symm hxy.symm hby.ne.symm hcy.ne.symm ha
  have hdy := triangle_nondegenerate h hbx.symm hbc hcx
  have hcomp := weight_composition (a := p a) (y := p y) hdy
  have hy₀ : 0 < barycentricWeights (p a) (p b) (p c) (p y) 0 := by
    rw [hcomp]
    exact mul_pos (hty 0) hx₀
  obtain ⟨_,hy₁,hy₂⟩ | hybad | hybad := outside_weights h hab hbc hca hay hby hcy hy
  · have ha' := reverse_interior hy₁ hy₂ hy₀
    have htx := edge_keeps_interior h hby.symm hbc hcy hax
      hay.ne hab.ne hca.ne.symm hxy hbx.ne.symm hcx.ne.symm ha'
    have hdx := triangle_nondegenerate h hby.symm hbc hcy
    have hcomp' := weight_composition (a := p a) (y := p x) hdx
    have htylt : barycentricWeights (p x) (p b) (p c) (p y) 0 < 1 := by
      have hz := sum_barycentricWeights (p x) (p b) (p c) (p y) hdy
      rw [Fin.sum_univ_three] at hz
      linarith only [hz, hty 1, hty 2]
    have htxlt : barycentricWeights (p y) (p b) (p c) (p x) 0 < 1 := by
      have hz := sum_barycentricWeights (p y) (p b) (p c) (p x) hdx
      rw [Fin.sum_univ_three] at hz
      linarith only [hz, htx 1, htx 2]
    have hyx := mul_lt_mul_of_pos_right htylt hx₀
    have hxy' := mul_lt_mul_of_pos_right htxlt hy₀
    rw [← hcomp, one_mul] at hyx
    rw [← hcomp', one_mul] at hxy'
    exact hyx.not_ge hxy'.le
  · exact hybad.2.2.not_gt hy₀
  · exact hybad.2.1.not_gt hy₀

theorem some_apex_interior {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c x y : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hcx : G.Adj c x)
    (hay : G.Adj a y) (hby : G.Adj b y) (hcy : G.Adj c y) (hxy : x ≠ y) :
    StrictInterior (p a) (p b) (p c) (p x) ∨ StrictInterior (p a) (p b) (p c) (p y) := by
  by_contra! hn
  obtain hx | hx | hx := outside_weights h hab hbc hca hax hbx hcx hn.1
  · exact both_outside_forbidden h hab hbc hca hax hbx hcx hay hby hcy hxy hx.1 hx.2.1 hx.2.2 hn.2
  · obtain ⟨h₀,h₁,h₂⟩ := weight_cycle (p a) (p b) (p c) (p x)
    exact both_outside_forbidden h hbc hca hab hbx hcx hax hby hcy hay hxy
      (h₀.symm ▸ hx.1) (h₁.symm ▸ hx.2.1) (h₂.symm ▸ hx.2.2)
      (fun hi => hn.2 ((interior_cycle _ _ _ _).mp hi))
  · obtain ⟨h₀,h₁,h₂⟩ := weight_cycle (p a) (p b) (p c) (p x)
    obtain ⟨g₀,g₁,g₂⟩ := weight_cycle (p b) (p c) (p a) (p x)
    exact both_outside_forbidden h hca hab hbc hcx hax hbx hcy hay hby hxy
      ((g₀.trans h₁).symm ▸ hx.1) ((g₁.trans h₂).symm ▸ hx.2.1) ((g₂.trans h₀).symm ▸ hx.2.2)
      (fun hi => hn.2 ((interior_cycle _ _ _ _).mp ((interior_cycle _ _ _ _).mp hi)))

end GridDimensions
