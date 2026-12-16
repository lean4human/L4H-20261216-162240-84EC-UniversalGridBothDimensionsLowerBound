import ChainGraph

namespace GridDimensions

def blockLow {n r k b : ℕ} (hc : r+3*k ≤ n) (f : Fin n → Fin b) (i : Fin k) : Fin b :=
  min (f (chainVertex hc i 0)) (min (f (chainVertex hc i 1)) (f (chainVertex hc i 2)))

def blockHigh {n r k b : ℕ} (hc : r+3*k ≤ n) (f : Fin n → Fin b) (i : Fin k) : Fin b :=
  max (f (chainVertex hc i 0)) (max (f (chainVertex hc i 1)) (f (chainVertex hc i 2)))

theorem extremum_member {A : Type*} [LinearOrder A] (a b c : A) (j : Fin 2) :
    let v : Fin 3 → A := ![a,b,c]
    ∃ i, v i = if j = 0 then min a (min b c) else max a (max b c) := by
  dsimp only
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    rcases le_total b c with h | h
    · rw [min_eq_left h]
      rcases le_total a b with g | g
      · exact ⟨0,(min_eq_left g).symm⟩
      · exact ⟨1,(min_eq_right g).symm⟩
    · rw [min_eq_right h]
      rcases le_total a c with g | g
      · exact ⟨0,(min_eq_left g).symm⟩
      · exact ⟨2,(min_eq_right g).symm⟩
  · rw [ite_eq_right hj]
    rcases le_total b c with h | h
    · rw [max_eq_right h]
      rcases le_total a c with g | g
      · exact ⟨2,(max_eq_right g).symm⟩
      · exact ⟨0,(max_eq_left g).symm⟩
    · rw [max_eq_left h]
      rcases le_total a b with g | g
      · exact ⟨1,(max_eq_right g).symm⟩
      · exact ⟨0,(max_eq_left g).symm⟩

theorem inner_axis {n r k b : ℕ} {p : Fin n → Pt45} (h : Strict45 (chainGraph n) p)
    (hc : r+3*k ≤ n) (f : Fin n → Fin b) (d : Fin 2) (hf : ∀ i, ((f i).val : ℝ) = p i d)
    (i : Fin k) (u : Fin n)
    (hu : StrictInterior (p (chainVertex hc i 0)) (p (chainVertex hc i 1))
      (p (chainVertex hc i 2)) (p u)) :
    blockLow hc f i < f u ∧ f u < blockHigh hc f i := by
  have h := interior_between_min_max (chain_block_nondegenerate hc h i) hu d
  simp_rw [← hf] at h
  constructor
  · change (blockLow hc f i).val < (f u).val
    exact_mod_cast h.1
  · change (f u).val < (blockHigh hc f i).val
    exact_mod_cast h.2

theorem grid_axis_bound {n b : ℕ} {p : Fin n → Pt45} (h : Strict45 (chainGraph n) p)
    (f : Fin n → Fin b) (d : Fin 2) (hf : ∀ i, ((f i).val : ℝ) = p i d) : n ≤ 3*b := by
  classical
  let r := n%3
  let k := n/3
  have hn : r+3*k = n := Nat.mod_add_div n 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  let v := chainVertex hn.le
  let l := blockLow hn.le f
  let u := blockHigh hn.le f
  let Left (i : Fin k) : Prop := ∀ z : Fin n, z.val < r+3*i.val →
    StrictInterior (p (v i 0)) (p (v i 1)) (p (v i 2)) (p z)
  let Right (i : Fin k) : Prop := ∀ z : Fin n, r+3*i.val+2 < z.val →
    StrictInterior (p (v i 0)) (p (v i 1)) (p (v i 2)) (p z)
  have hR (i : Fin k) (hi : ¬Left i) : Right i := by
    have hlt : r+3*i.val+2 < n := (v i 2).isLt
    exact (chain_triangle_inset h hlt).resolve_left hi
  let side (i : Fin k) : Bool := decide (Left i)
  let endCoord (i : Fin k) (j : Fin 2) : Fin b := if j=0 then l i else u i
  have end_member (i : Fin k) (j : Fin 2) : ∃ z : Fin 3, f (v i z) = endCoord i j := by
    obtain ⟨z,hz⟩ := extremum_member (f (v i 0)) (f (v i 1)) (f (v i 2)) j
    refine ⟨z,?_⟩
    have h : z=0 ∨ z=1 ∨ z=2 := by fin_cases z <;> simp
    rcases h with rfl | rfl | rfl <;> exact hz
  have ends_lt (i : Fin k) : l i < u i := by
    have hn := axis_diverse (chain_block_nondegenerate hn.le h i) d
    simp_rw [← hf] at hn
    change (l i).val < (u i).val
    exact_mod_cast hn
  have not_end {i : Fin k} {z : Fin n}
      (hz : StrictInterior (p (v i 0)) (p (v i 1)) (p (v i 2)) (p z)) (j : Fin 2) :
      f z ≠ endCoord i j := by
    have hb := inner_axis h hn.le f d hf i z hz
    by_cases h : j=0
    · simpa [endCoord, h] using ne_of_gt hb.1
    · simpa [endCoord, h] using ne_of_lt hb.2
  have inter_blocks (i i' : Fin k) (hi : i < i') (j j' : Fin 2) (hs : side i = side i') :
      endCoord i j ≠ endCoord i' j' := by
    by_cases hL : Left i
    · have hL' : Left i' := by
        have h := hs
        simp [side, hL] at h
        exact h
      obtain ⟨z,hz⟩ := end_member i j
      rw [← hz]
      apply not_end (hL' (v i z) ?_)
      have hz₀ := z.isLt
      change i.val < i'.val at hi
      change r+3*i.val+z.val < r+3*i'.val
      omega
    · have hL' : ¬Left i' := by
        have h := hs
        simp [side, hL] at h
        exact h
      obtain ⟨z,hz⟩ := end_member i' j'
      rw [← hz]
      apply Ne.symm
      apply not_end (hR i hL (v i' z) ?_)
      change i.val < i'.val at hi
      change r+3*i.val+2 < r+3*i'.val+z.val
      omega
  let extra := if r=0 then 0 else 1
  have hep (z : Fin extra) : 0 < r := by
    have hh := z.isLt
    by_contra! h
    have he : r=0 := by omega
    simp [extra, he] at hh
  let extraVertex (z : Fin extra) : Fin n := ⟨0,by have := hep z; omega⟩
  let classify : (Fin k × Fin 2) ⊕ Fin extra → Fin b × Bool :=
    Sum.elim (fun a => (endCoord a.1 a.2,side a.1)) (fun z => (f (extraVertex z),true))
  have hmix (a : Fin k × Fin 2) (z : Fin extra) :
      classify (.inl a) ≠ classify (.inr z) := by
    intro he
    have hs : side a.1 = true := congrArg Prod.snd he
    have hc : endCoord a.1 a.2 = f (extraVertex z) := congrArg Prod.fst he
    have hL : Left a.1 := of_decide_eq_true hs
    have hin := hL (extraVertex z) (by
      change 0 < r+3*a.1.val
      have := hep z
      omega)
    exact not_end hin a.2 hc.symm
  have hinj : Function.Injective classify := by
    intro a b' he
    cases a with
    | inl a =>
      cases b' with
      | inl b' =>
        have hside : side a.1 = side b'.1 := congrArg Prod.snd he
        have hval : endCoord a.1 a.2 = endCoord b'.1 b'.2 := congrArg Prod.fst he
        obtain hlt | heq | hgt := lt_trichotomy a.1 b'.1
        · exact False.elim (inter_blocks _ _ hlt _ _ hside hval)
        · apply congrArg Sum.inl
          apply Prod.ext heq
          by_contra hne
          have cases₂ (j : Fin 2) : j=0 ∨ j=1 := by fin_cases j <;> simp
          have ha := cases₂ a.2
          have hb := cases₂ b'.2
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> try exact hne (ha.trans hb.symm)
          · have hlt := ends_lt a.1
            simp [ha,hb,endCoord,← heq,ne_of_lt hlt] at hval
          · have hlt := ends_lt a.1
            simp [ha,hb,endCoord,← heq,ne_of_gt hlt] at hval
        · exact False.elim (inter_blocks _ _ hgt _ _ hside.symm hval.symm)
      | inr b' => exact False.elim (hmix a b' he)
    | inr a =>
      cases b' with
      | inl b' => exact False.elim (hmix b' a he.symm)
      | inr b' =>
        apply congrArg Sum.inr
        apply Fin.ext
        have h : extra = 1 := by have := hep a; simp [extra, show r ≠ 0 by omega]
        have := a.isLt
        have := b'.isLt
        omega
  have hcard := Fintype.card_le_of_injective classify hinj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hcard
  by_cases he : r = 0
  · simp [extra, he] at hcard
    omega
  · simp [extra, he] at hcard
    omega

end GridDimensions
