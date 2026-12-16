import TwoApex

namespace GridDimensions

def chainGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val ≤ v.val+3 ∧ v.val ≤ u.val+3
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem chain_adj {n : ℕ} {u v : Fin n} (h₀ : u.val < v.val) (h₁ : v.val ≤ u.val+3) :
    (chainGraph n).Adj u v :=
  ⟨fun h => (Nat.ne_of_lt h₀) (congrArg Fin.val h),by omega,h₁⟩

theorem interior_propagate_right {n : ℕ} {p : Fin n → Pt45}
    (h : Strict45 (chainGraph n) p) {a b c i j : Fin n}
    (hab : (chainGraph n).Adj a b) (hbc : (chainGraph n).Adj b c) (hca : (chainGraph n).Adj c a)
    (hi : a.val < i.val ∧ b.val < i.val ∧ c.val < i.val)
    (hij : i ≤ j) (hint : StrictInterior (p a) (p b) (p c) (p i)) :
    StrictInterior (p a) (p b) (p c) (p j) := by
  induction hji : j.val - i.val using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hj : i = j
    · simpa only [← hj] using hint
    have hlt : i.val < j.val := lt_of_le_of_ne hij (fun hh => hj (Fin.ext hh))
    let k : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
    have hk : k.val = j.val-1 := rfl
    have hki : i ≤ k := by change i.val ≤ j.val-1; omega
    have hkd : k.val-i.val < d := by omega
    have hk' := ih _ hkd hki rfl
    have hv : (chainGraph n).Adj k j := chain_adj (by omega) (by omega)
    have hn (u : Fin n) (hu : u.val < i.val) : k ≠ u ∧ j ≠ u := by
      constructor <;> intro he <;> have he' := congrArg Fin.val he <;> omega
    exact edge_keeps_interior h hab hbc hca hv (hn a hi.1).1 (hn b hi.2.1).1 (hn c hi.2.2).1
      (hn a hi.1).2 (hn b hi.2.1).2 (hn c hi.2.2).2 hk'

theorem interior_propagate_left {n : ℕ} {p : Fin n → Pt45}
    (h : Strict45 (chainGraph n) p) {a b c i j : Fin n}
    (hab : (chainGraph n).Adj a b) (hbc : (chainGraph n).Adj b c) (hca : (chainGraph n).Adj c a)
    (hi : i.val < a.val ∧ i.val < b.val ∧ i.val < c.val)
    (hij : j ≤ i) (hint : StrictInterior (p a) (p b) (p c) (p i)) :
    StrictInterior (p a) (p b) (p c) (p j) := by
  induction hji : i.val - j.val using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hj : i = j
    · simpa only [← hj] using hint
    have hlt : j.val < i.val := lt_of_le_of_ne hij (fun hh => hj (Fin.ext hh.symm))
    let k : Fin n := ⟨j.val+1, by have := i.isLt; omega⟩
    have hk : k.val = j.val+1 := rfl
    have hki : k ≤ i := by change j.val+1 ≤ i.val; omega
    have hkd : i.val-k.val < d := by omega
    have hk' := ih _ hkd hki rfl
    have hv : (chainGraph n).Adj j k := chain_adj (by omega) (by omega)
    have hn (u : Fin n) (hu : i.val < u.val) : k ≠ u ∧ j ≠ u := by
      constructor <;> intro he <;> have he' := congrArg Fin.val he <;> omega
    exact edge_keeps_interior h hab hbc hca hv.symm (hn a hi.1).1 (hn b hi.2.1).1 (hn c hi.2.2).1
      (hn a hi.1).2 (hn b hi.2.1).2 (hn c hi.2.2).2 hk'

theorem chain_separator {n : ℕ} {p : Fin n → Pt45} (h : Strict45 (chainGraph n) p)
    (k : ℕ) (hk : 0 < k) (hk' : k+3 < n) :
    let a : Fin n := ⟨k,by omega⟩
    let b : Fin n := ⟨k+1,by omega⟩
    let c : Fin n := ⟨k+2,by omega⟩
    (∀ i : Fin n, i.val < k → StrictInterior (p a) (p b) (p c) (p i)) ∨
    (∀ i : Fin n, k+2 < i.val → StrictInterior (p a) (p b) (p c) (p i)) := by
  dsimp only
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,by omega⟩
  let c : Fin n := ⟨k+2,by omega⟩
  let x : Fin n := ⟨k-1,by omega⟩
  let y : Fin n := ⟨k+3,hk'⟩
  have hab : (chainGraph n).Adj a b := chain_adj (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
  have hbc : (chainGraph n).Adj b c := chain_adj (by dsimp [b,c]; omega) (by dsimp [b,c]; omega)
  have hac : (chainGraph n).Adj a c := chain_adj (by dsimp [a,c]; omega) (by dsimp [a,c]; omega)
  have hxa : (chainGraph n).Adj x a := chain_adj (by dsimp [x,a]; omega) (by dsimp [x,a]; omega)
  have hxb : (chainGraph n).Adj x b := chain_adj (by dsimp [x,b]; omega) (by dsimp [x,b]; omega)
  have hxc : (chainGraph n).Adj x c := chain_adj (by dsimp [x,c]; omega) (by dsimp [x,c]; omega)
  have hay : (chainGraph n).Adj a y := chain_adj (by dsimp [a,y]; omega) (by dsimp [a,y]; omega)
  have hby : (chainGraph n).Adj b y := chain_adj (by dsimp [b,y]; omega) (by dsimp [b,y]; omega)
  have hcy : (chainGraph n).Adj c y := chain_adj (by dsimp [c,y]; omega) (by dsimp [c,y]; omega)
  have hxy : x ≠ y := by
    intro he
    have hh := congrArg Fin.val he
    change k-1 = k+3 at hh
    omega
  obtain hx | hy := some_apex_interior h hab hbc hac.symm
    hxa.symm hxb.symm hxc.symm hay hby hcy hxy
  · left
    intro i hi
    exact interior_propagate_left h hab hbc hac.symm
      (by dsimp [a,b,c,x]; omega) (j := i) (by change i.val ≤ k-1; omega) hx
  · right
    intro i hi
    exact interior_propagate_right h hab hbc hac.symm
      (by dsimp [a,b,c,y]; omega) (j := i) (by change k+3 ≤ i.val; omega) hy

end GridDimensions

namespace GridDimensions

theorem chain_triangle_inset {n : ℕ} {p : Fin n → Pt45}
    (h : Strict45 (chainGraph n) p) {k : ℕ} (hk : k+2 < n) :
    let a : Fin n := ⟨k,by omega⟩
    let b : Fin n := ⟨k+1,by omega⟩
    let c : Fin n := ⟨k+2,hk⟩
    (∀ i : Fin n, i.val < k → StrictInterior (p a) (p b) (p c) (p i)) ∨
    (∀ i : Fin n, k+2 < i.val → StrictInterior (p a) (p b) (p c) (p i)) := by
  by_cases h₀ : k = 0
  · left
    intro i hi
    omega
  by_cases h₁ : k+3 < n
  · exact chain_separator h k (by omega) h₁
  · right
    intro i hi
    have := i.isLt
    omega

def chainVertex {n r k : ℕ} (h : r+3*k ≤ n) (i : Fin k) (j : Fin 3) : Fin n :=
  ⟨r+3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem chain_block_nondegenerate {n r k : ℕ} (hcount : r+3*k ≤ n)
    {p : Fin n → Pt45} (h : Strict45 (chainGraph n) p) (i : Fin k) :
    orientation (p (chainVertex hcount i 0)) (p (chainVertex hcount i 1))
      (p (chainVertex hcount i 2)) ≠ 0 := by
  apply triangle_nondegenerate h
  · exact chain_adj (by simp [chainVertex]) (by simp [chainVertex])
  · exact chain_adj (by simp [chainVertex]) (by simp [chainVertex])
  · apply SimpleGraph.Adj.symm
    exact chain_adj (by simp [chainVertex]) (by simp [chainVertex])

theorem axis_diverse {a b c : Pt45} (hn : orientation a b c ≠ 0) (d : Fin 2) :
    min (a d) (min (b d) (c d)) < max (a d) (max (b d) (c d)) := by
  have ha₀ : min (a d) (min (b d) (c d)) ≤ a d := min_le_left _ _
  have ha₁ : a d ≤ max (a d) (max (b d) (c d)) := le_max_left _ _
  have hb₀ : min (a d) (min (b d) (c d)) ≤ b d := (min_le_right _ _).trans (min_le_left _ _)
  have hb₁ : b d ≤ max (a d) (max (b d) (c d)) := (le_max_left _ _).trans (le_max_right _ _)
  have hc₀ : min (a d) (min (b d) (c d)) ≤ c d := (min_le_right _ _).trans (min_le_right _ _)
  have hc₁ : c d ≤ max (a d) (max (b d) (c d)) := (le_max_right _ _).trans (le_max_right _ _)
  by_contra! h
  have hba : b d = a d := le_antisymm (hb₁.trans (h.trans ha₀)) (ha₁.trans (h.trans hb₀))
  have hca : c d = a d := le_antisymm (hc₁.trans (h.trans ha₀)) (ha₁.trans (h.trans hc₀))
  apply hn
  have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  rcases hd with rfl | rfl <;> simp [orientation, hba, hca]

end GridDimensions
