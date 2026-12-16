import ChainRealization

namespace GridDimensions

theorem segment_weight_bounds {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hxy : y < x) : y < a*x+b*y ∧ a*x+b*y < x := by
  constructor
  · have h : 0 < a*(x-y) := mul_pos ha (sub_pos.mpr hxy)
    nlinarith only [h, congrArg (fun s : ℝ => s*y) hab]
  · have h : 0 < b*(x-y) := mul_pos hb (sub_pos.mpr hxy)
    nlinarith only [h, congrArg (fun s : ℝ => s*x) hab]

theorem same_ray_edges {n : ℕ} {i j x y : Fin n} (hij : (chainGraph n).Adj i j)
    (hxy : (chainGraph n).Adj x y) (hi : i < j) (hx : x < y)
    (hr₁ : ray i = ray j) (hr₂ : ray x = ray y) (hr : ray i = ray x)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b=1) (ht : c+d=1) (he : a*scale i+b*scale j = c*scale x+d*scale y) :
    s(i,j) = s(x,y) := by
  have hgap := same_ray_gap hr₁ hi
  have hgap' := same_ray_gap hr₂ hx
  have hj : j.val = i.val+3 := le_antisymm hij.2.2 hgap
  have hy : y.val = x.val+3 := le_antisymm hxy.2.2 hgap'
  have H := segment_weight_bounds ha hb hs (scale_lt_of_same_ray hr₁ hi)
  have H' := segment_weight_bounds hc hd ht (scale_lt_of_same_ray hr₂ hx)
  rcases lt_trichotomy i x with hl | hl | hl
  · have hgap := same_ray_gap hr hl
    have hle : scale x ≤ scale j := by
      rcases lt_or_eq_of_le (show j.val ≤ x.val by omega) with h | h
      · exact (scale_lt_of_same_ray (hr₁.symm.trans hr) h).le
      · rw [Fin.ext h]
    linarith only [H.1,H'.2,hle,he]
  · subst x
    have hy' : j = y := Fin.ext (by omega)
    rw [hy']
  · have hgap := same_ray_gap hr.symm hl
    have hle : scale i ≤ scale y := by
      rcases lt_or_eq_of_le (show y.val ≤ i.val by omega) with h | h
      · exact (scale_lt_of_same_ray (hr₂.symm.trans hr.symm) h).le
      · rw [Fin.ext h]
    linarith only [H'.1,H.2,hle,he]

theorem endpoints_in_order {n : ℕ} {i j x y : Fin n} (hij : (chainGraph n).Adj i j)
    (hxy : (chainGraph n).Adj x y) (hi : i < x) (h₁ : ray i = ray x) (h₂ : ray j = ray y)
    (hr : ray i ≠ ray j) : j ≤ y := by
  by_contra! hn
  have hgap₁ := same_ray_gap h₁ hi
  have hgap₂ := same_ray_gap h₂.symm hn
  have he : x.val = j.val := by
    have h := hij.2.2
    have g := hxy.2.1
    omega
  have hv : x = j := Fin.ext he
  exact hr (h₁.trans (congrArg ray hv))

theorem parallel_radii_no_cross {A B C D a b c d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b=1) (ht : c+d=1) (h₁ : a*A=c*C) (h₂ : b*B=d*D)
    (hC : C ≤ A) (hD : D ≤ B) (hstrict : C < A ∨ D < B) : False := by
  have ha : a ≤ c := by
    apply (mul_le_mul_iff_of_pos_right hA).mp
    rw [h₁]
    exact mul_le_mul_of_nonneg_left hC hc.le
  have hb : b ≤ d := by
    apply (mul_le_mul_iff_of_pos_right hB).mp
    rw [h₂]
    exact mul_le_mul_of_nonneg_left hD hd.le
  rcases hstrict with h | h
  · have : a < c := by
      apply (mul_lt_mul_iff_of_pos_right hA).mp
      rw [h₁]
      exact mul_lt_mul_of_pos_left h hc
    linarith only [hs,ht,this,hb]
  · have : b < d := by
      apply (mul_lt_mul_iff_of_pos_right hB).mp
      rw [h₂]
      exact mul_lt_mul_of_pos_left h hd
    linarith only [hs,ht,this,ha]

theorem distinct_ray_edges {n : ℕ} {i j x y : Fin n} (hij : (chainGraph n).Adj i j)
    (hxy : (chainGraph n).Adj x y) (hr : ray i ≠ ray j)
    (h₁ : ray i = ray x) (h₂ : ray j = ray y)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b=1) (ht : c+d=1) (hA : a*scale i=c*scale x) (hB : b*scale j=d*scale y) :
    s(i,j) = s(x,y) := by
  have weak (u v : Fin n) (hr : ray u = ray v) (h : u ≤ v) : scale v ≤ scale u := by
    rcases lt_or_eq_of_le h with hv | hv
    · exact (scale_lt_of_same_ray hr hv).le
    · rw [hv]
  rcases lt_trichotomy i x with hix | hex | hxi
  · have h := endpoints_in_order hij hxy hix h₁ h₂ hr
    exact False.elim (parallel_radii_no_cross (scale_pos i) (scale_pos j) hc hd hs ht hA hB
      (weak i x h₁ hix.le) (weak j y h₂ h) (Or.inl (scale_lt_of_same_ray h₁ hix)))
  · subst x
    rcases lt_trichotomy j y with h | h | h
    · exact False.elim (parallel_radii_no_cross (scale_pos i) (scale_pos j) hc hd hs ht hA hB
        le_rfl (weak j y h₂ h.le) (Or.inr (scale_lt_of_same_ray h₂ h)))
    · rw [h]
    · exact False.elim (parallel_radii_no_cross (scale_pos i) (scale_pos y) ha hb ht hs hA.symm hB.symm
        le_rfl (weak y j h₂.symm h.le) (Or.inr (scale_lt_of_same_ray h₂.symm h)))
  · have hr' : ray x ≠ ray y := fun h => hr (h₁.trans (h.trans h₂.symm))
    have h := endpoints_in_order hxy hij hxi h₁.symm h₂.symm hr'
    exact False.elim (parallel_radii_no_cross (scale_pos x) (scale_pos y) ha hb ht hs hA.symm hB.symm
      (weak x i h₁.symm hxi.le) (weak y j h₂.symm h) (Or.inl (scale_lt_of_same_ray h₁.symm hxi)))

end GridDimensions

namespace GridDimensions

theorem same_ray_edges_unordered {n : ℕ} {i j x y : Fin n}
    (hij : (chainGraph n).Adj i j) (hxy : (chainGraph n).Adj x y)
    (hr₁ : ray i = ray j) (hr₂ : ray x = ray y) (hr : ray i = ray x)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b=1) (ht : c+d=1) (he : a*scale i+b*scale j = c*scale x+d*scale y) :
    s(i,j) = s(x,y) := by
  have left_ordered : ∀ {u v : Fin n} {e f : ℝ},
      (chainGraph n).Adj u v → u < v → ray u = ray v → ray u = ray x →
      0 < e → 0 < f → e+f=1 →
      e*scale u+f*scale v = c*scale x+d*scale y → s(u,v) = s(x,y) := by
    intro u v e f huv hlt huv' hr' he₀ hf₀ hef heq
    rcases lt_or_gt_of_ne hxy.ne with h₂ | h₂
    · exact same_ray_edges huv hxy hlt h₂ huv' hr₂ hr' he₀ hf₀ hc hd hef ht heq
    · exact (same_ray_edges huv hxy.symm hlt h₂ huv' hr₂.symm (hr'.trans hr₂)
        he₀ hf₀ hd hc hef (by linarith) (by linarith)).trans Sym2.eq_swap
  rcases lt_or_gt_of_ne hij.ne with h₁ | h₁
  · exact left_ordered hij h₁ hr₁ hr ha hb hs he
  · have h := left_ordered hij.symm h₁ hr₁.symm (hr₁.symm.trans hr) hb ha
      (by linarith) (by linarith)
    simpa only [Sym2.eq_swap] using h

theorem positive_intersection_edges_equal {n : ℕ} {i j x y : Fin n}
    (hij : (chainGraph n).Adj i j) (hxy : (chainGraph n).Adj x y)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b=1) (ht : c+d=1)
    (h : a • realization i + b • realization j = c • realization x + d • realization y) :
    s(i,j) = s(x,y) := by
  obtain ⟨hp,hp₀⟩ := mix_coeffs i j ha.le hb.le
  obtain ⟨hq,hq₀⟩ := mix_coeffs x y hc.le hd.le
  have he := unique_coeffs hp hq hp₀ hq₀ (by
    rw [coordsOfCoeffs_mix,coordsOfCoeffs_mix]
    simpa only [coordsOfCoeffs_point] using h)
  have hmatch (k : Fin 3) : (k = ray i ∨ k = ray j) ↔ (k = ray x ∨ k = ray y) := by
    rw [← mixed_coeff_positive (i := i) (j := j) ha hb,
      ← mixed_coeff_positive (i := x) (j := y) hc hd, congrFun he k]
  have hs' (e f : Fin n) (hr : ray e = ray f) (l : Fin 3) (hl : l = ray e)
      (u v : ℝ) : u*embeddingCoeffs e l + v*embeddingCoeffs f l = u*scale e+v*scale f := by
    simp only [embeddingCoeffs, hl, hr, ite_true]
  by_cases hr : ray i = ray j
  · have hx := ((hmatch (ray x)).mpr (Or.inl rfl)).elim id (fun h => h.trans hr.symm)
    have hy := ((hmatch (ray y)).mpr (Or.inr rfl)).elim id (fun h => h.trans hr.symm)
    have hz := hx.trans hy.symm
    have hw := congrFun he (ray i)
    change a*embeddingCoeffs i (ray i)+b*embeddingCoeffs j (ray i)=
      c*embeddingCoeffs x (ray i)+d*embeddingCoeffs y (ray i) at hw
    rw [hs' i j hr _ rfl, hs' x y hz _ hx.symm] at hw
    exact same_ray_edges_unordered hij hxy hr hz hx.symm ha hb hc hd hs ht hw
  have hdistinct (u v : Fin n) (huv : (chainGraph n).Adj u v) (c d : ℝ)
      (hc : 0 < c) (hd : 0 < d) (ht : c+d=1)
      (h₁ : ray i = ray u) (h₂ : ray j = ray v)
      (hw : ∀ k, a*embeddingCoeffs i k+b*embeddingCoeffs j k =
          c*embeddingCoeffs u k+d*embeddingCoeffs v k) :
      s(i,j) = s(u,v) := by
    have hA := hw (ray i)
    have hB := hw (ray j)
    have hA' : a*scale i=c*scale u := by
      simp only [embeddingCoeffs, ← h₁, ← h₂, hr, ite_false, ite_true, mul_zero, add_zero] at hA
      exact hA
    have hB' : b*scale j=d*scale v := by
      simp only [embeddingCoeffs, ← h₁, ← h₂, Ne.symm hr, ite_false, ite_true, mul_zero, zero_add] at hB
      exact hB
    exact distinct_ray_edges hij huv hr h₁ h₂ ha hb hc hd hs ht hA' hB'
  obtain hix | hiy := (hmatch (ray i)).mp (Or.inl rfl)
  · have hjy := ((hmatch (ray j)).mp (Or.inr rfl)).resolve_left (fun h => hr (hix.trans h.symm))
    exact hdistinct x y hxy c d hc hd ht hix hjy (congrFun he)
  · have hjx := ((hmatch (ray j)).mp (Or.inr rfl)).resolve_right (fun h => hr (hiy.trans h.symm))
    have he' (k : Fin 3) := (congrFun he k).trans (add_comm _ _)
    have hh := hdistinct y x hxy.symm d c hd hc (by linarith) hiy hjx he'
    exact hh.trans (Sym2.eq_swap)

theorem planar_chain (n : ℕ) : planar45 (chainGraph n) := by
  refine ⟨realization, ⟨realization_inj, ?_⟩, fun _ _ hadj _ => realization_no_vertex_on_edge hadj⟩
  intro i j x y hij hxy hne z hz
  have vertex_common (v : Fin n) (hv : v = i ∨ v = j) (hv' : v = x ∨ v = y)
      (he : realization v = z) :
      z ∈ realization '' (({i,j} : Set (Fin n)) ∩ {x,y}) := by
    exact ⟨v, ⟨by simpa using hv,by simpa using hv'⟩,he⟩
  have hzi := hz.1
  have hzx := hz.2
  obtain ⟨⟨a,b,ha,hb,hs,he⟩, ⟨c,d,hc,hd,ht,he'⟩⟩ := hz
  rcases ha.eq_or_lt with ha | ha
  · have hh : b=1 := by linarith
    rw [← ha,hh,zero_smul,one_smul,zero_add] at he
    exact vertex_common j (.inr rfl) (realization_no_vertex_on_edge hxy (he ▸ hzx)) he
  rcases hb.eq_or_lt with hb | hb
  · have hh : a=1 := by linarith
    rw [← hb,hh,zero_smul,one_smul,add_zero] at he
    exact vertex_common i (.inl rfl) (realization_no_vertex_on_edge hxy (he ▸ hzx)) he
  rcases hc.eq_or_lt with hc | hc
  · have hh : d=1 := by linarith
    rw [← hc,hh,zero_smul,one_smul,zero_add] at he'
    exact vertex_common y (realization_no_vertex_on_edge hij (he' ▸ hzi)) (.inr rfl) he'
  rcases hd.eq_or_lt with hd | hd
  · have hh : c=1 := by linarith
    rw [← hd,hh,zero_smul,one_smul,add_zero] at he'
    exact vertex_common x (realization_no_vertex_on_edge hij (he' ▸ hzi)) (.inl rfl) he'
  exact False.elim (hne (positive_intersection_edges_equal hij hxy ha hb hc hd hs ht (he.trans he'.symm)))

end GridDimensions
