import TriangleSeparation

namespace GridDimensions

theorem no_disjoint_crossing {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c d : Fin n} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IsEmpty ↑(segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)) := by
  have hedges : s(a,b) ≠ s(c,d) := by
    intro he
    have hm : a ∈ s(c,d) := by rw [← he]; simp
    simp only [Sym2.mem_iff] at hm
    exact hm.elim hac had
  refine ⟨fun z => ?_⟩
  obtain ⟨w,hw,_⟩ := h.1.2 a b c d hab hcd hedges z.2
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with ⟨ha | hb, hc | hd⟩
  · exact hac (ha.symm.trans hc)
  · exact had (ha.symm.trans hd)
  · exact hbc (hb.symm.trans hc)
  · exact hbd (hb.symm.trans hd)

theorem zero_orientation_on_some_edge {a b c : Pt45} (hab : a ≠ b) (h : orientation a b c = 0) :
    c ∈ segment ℝ a b ∨ a ∈ segment ℝ b c ∨ b ∈ segment ℝ c a := by
  have hd : ∃ i : Fin 2, b i - a i ≠ 0 := by
    by_contra! hn
    apply hab
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    exact (sub_eq_zero.mp (hn i)).symm
  obtain ⟨d,hd⟩ := hd
  let t := (c d - a d) / (b d - a d)
  have ht : t * (b d - a d) = c d - a d := div_mul_cancel₀ _ hd
  have hx : c = (1-t) • a + t • b := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    change c i = (1-t) * a i + t * b i
    by_cases he : i = d
    · subst i
      linarith only [ht]
    have hcross : (b d-a d)*(c i-a i) = (b i-a i)*(c d-a d) := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hd' : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      rcases hi with rfl | rfl <;> rcases hd' with rfl | rfl <;>
        first | exact False.elim (he rfl) | unfold orientation at h; linarith only [h]
    apply mul_left_cancel₀ hd
    rw [show (b d-a d) * c i = (b d-a d)*(c i-a i)+(b d-a d)*a i by ring, hcross, ← ht]
    ring
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · right; left
    refine ⟨-t/(1-t), 1/(1-t), div_nonneg (by linarith) (by linarith),
      div_nonneg (by norm_num) (by linarith), ?_, ?_⟩
    · rw [← add_div]
      have ht' : 1-t ≠ 0 := by linarith
      rw [add_comm, ← sub_eq_add_neg, div_self ht']
    · apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      funext i
      change -t/(1-t)*b i + 1/(1-t)*c i = a i
      rw [congrArg (fun v : Pt45 => v i) hx]
      change -t/(1-t)*b i + 1/(1-t)*((1-t)*a i+t*b i) = a i
      have hn : 1-t ≠ 0 := by linarith
      field_simp
      ring
  · left
    exact ⟨1-t,t,by linarith,by linarith,by ring,hx.symm⟩
  · by_cases htle : t ≤ 1
    · left
      exact ⟨1-t,t,by linarith,hpos.le,by ring,hx.symm⟩
    · right; right
      refine ⟨1/t,1-1/t,div_nonneg (by norm_num) hpos.le,?_,by ring,?_⟩
      · exact sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
      · apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        funext i
        change 1/t*c i+(1-1/t)*a i = b i
        rw [congrArg (fun v : Pt45 => v i) hx]
        change 1/t*((1-t)*a i+t*b i)+(1-1/t)*a i = b i
        field_simp
        ring

theorem triangle_nondegenerate {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : orientation (p a) (p b) (p c) ≠ 0 := by
  intro he
  rcases zero_orientation_on_some_edge (fun e => hab.ne (h.1.1 e)) he with h₁ | h₂ | h₃
  · exact (h.2 a b hab c h₁).elim hca.ne hbc.ne.symm
  · exact (h.2 b c hbc a h₂).elim hab.ne hca.ne.symm
  · exact (h.2 c a hca b h₃).elim hbc.ne hab.ne.symm

theorem edge_keeps_interior {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {a b c u v : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (huv : G.Adj u v) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hu : StrictInterior (p a) (p b) (p c) (p u)) :
    StrictInterior (p a) (p b) (p c) (p v) := by
  by_contra hn
  obtain ⟨z,hz,hza | hzb | hzc⟩ := interior_exit (triangle_nondegenerate h hab hbc hca) hu hn
  · exact (no_disjoint_crossing h huv hab hua hub hva hvb).false ⟨z,hz,hza⟩
  · exact (no_disjoint_crossing h huv hbc hub huc hvb hvc).false ⟨z,hz,hzb⟩
  · exact (no_disjoint_crossing h huv hca huc hua hvc hva).false ⟨z,hz,hzc⟩

end GridDimensions
