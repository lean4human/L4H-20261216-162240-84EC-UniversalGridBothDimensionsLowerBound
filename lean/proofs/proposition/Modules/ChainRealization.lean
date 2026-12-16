import ChainGraph

namespace GridDimensions
open Finset

def layer {n : ℕ} (i : Fin n) : ℕ := i.val / 3

def ray {n : ℕ} (i : Fin n) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

noncomputable def scale {n : ℕ} (i : Fin n) : ℝ := (1/2 : ℝ)^layer i

noncomputable def realization {n : ℕ} (i : Fin n) : Pt45 :=
  WithLp.toLp 2 (fun j => scale i *
    (if ray i = j.castSucc then 1 else if ray i = 2 then -1 else 0))

theorem label_from_layer_and_ray {n : ℕ} (i : Fin n) :
    (ray i).val + 3 * layer i = i.val := Nat.mod_add_div _ _

theorem scale_pos {n : ℕ} (i : Fin n) : 0 < scale i := by
  exact pow_pos (by norm_num) _

theorem scale_lt {n : ℕ} {i j : Fin n} (h : layer i < layer j) : scale j < scale i := by
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

theorem same_ray_layer_inj {n : ℕ} {i j : Fin n} (h : ray i = ray j)
    (he : layer i = layer j) : i = j := by
  apply Fin.ext
  rw [← label_from_layer_and_ray i, ← label_from_layer_and_ray j, he, h]

noncomputable def embeddingCoeffs {n : ℕ} (i : Fin n) : Fin 3 → ℝ :=
  fun k => if k = ray i then scale i else 0

def coordsOfCoeffs (c : Fin 3 → ℝ) : Pt45 :=
  WithLp.toLp 2 (fun d => c d.castSucc - c 2)

theorem coordsOfCoeffs_point {n : ℕ} (i : Fin n) :
    coordsOfCoeffs (embeddingCoeffs i) = realization i := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext d
  have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  have casesRay (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hd with rfl | rfl <;> rcases casesRay (ray i) with hr | hr | hr <;>
    change (if _ = ray i then scale i else 0) - (if 2 = ray i then scale i else 0) =
      scale i * (if ray i = _ then 1 else if ray i = 2 then -1 else 0) <;>
    norm_num [hr, Fin.ext_iff]

theorem coordsOfCoeffs_mix (c e : Fin 3 → ℝ) (a b : ℝ) :
    coordsOfCoeffs (fun i => a*c i + b*e i) = a • coordsOfCoeffs c + b • coordsOfCoeffs e := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext d
  change (a*c d.castSucc+b*e d.castSucc)-(a*c 2+b*e 2) =
    a*(c d.castSucc-c 2)+b*(e d.castSucc-e 2)
  ring

theorem unique_coeffs {c e : Fin 3 → ℝ}
    (hc : ∀ k, 0 ≤ c k) (he : ∀ k, 0 ≤ e k)
    (hzc : ∃ k, c k = 0) (hze : ∃ k, e k = 0)
    (h : coordsOfCoeffs c = coordsOfCoeffs e) : c = e := by
  have dif (k : Fin 3) : c k - e k = c 2 - e 2 := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have hh := congrArg (fun x : Pt45 => x 0) h
      change c 0 - c 2 = e 0 - e 2 at hh
      linarith only [hh]
    · have hh := congrArg (fun x : Pt45 => x 1) h
      change c 1 - c 2 = e 1 - e 2 at hh
      linarith only [hh]
    · rfl
  obtain ⟨j,hj⟩ := hzc
  obtain ⟨k,hk⟩ := hze
  have h₁ := dif j
  have h₂ := dif k
  rw [hj] at h₁
  rw [hk] at h₂
  funext i
  linarith only [dif i,h₁,h₂,he j,hc k]

theorem ray_missing (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first
  | exact ⟨0, by decide, by decide⟩
  | exact ⟨1, by decide, by decide⟩
  | exact ⟨2, by decide, by decide⟩

theorem embeddingCoeffs_nonneg {n : ℕ} (i : Fin n) (j : Fin 3) :
    0 ≤ embeddingCoeffs i j := by
  unfold embeddingCoeffs
  split_ifs
  · exact (scale_pos _).le
  · rfl

theorem embeddingCoeffs_inj {n : ℕ} : Function.Injective (@embeddingCoeffs n) := by
  intro i j h
  have hr : ray i = ray j := by
    by_contra hn
    have hz := congrFun h (ray i)
    simp [embeddingCoeffs, hn, (scale_pos i).ne'] at hz
  have hs : scale i = scale j := by simpa only [embeddingCoeffs, ← hr, ite_true] using congrFun h (ray i)
  have hl : layer i = layer j := by
    rcases lt_trichotomy (layer i) (layer j) with he | he | he
    · exact False.elim ((scale_lt he).ne hs.symm)
    · exact he
    · exact False.elim ((scale_lt he).ne hs)
  exact same_ray_layer_inj hr hl

theorem realization_inj {n : ℕ} : Function.Injective (@realization n) := by
  intro i j h
  apply embeddingCoeffs_inj
  apply unique_coeffs
  · intro k
    exact embeddingCoeffs_nonneg i k
  · intro k
    exact embeddingCoeffs_nonneg j k
  · obtain ⟨k,hk,_⟩ := ray_missing (ray i) (ray j)
    exact ⟨k,by simp [embeddingCoeffs,hk]⟩
  · obtain ⟨k,_,hk⟩ := ray_missing (ray i) (ray j)
    exact ⟨k,by simp [embeddingCoeffs,hk]⟩
  · simpa only [coordsOfCoeffs_point] using h

theorem mix_coeffs {n : ℕ} (i j : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let c := fun k => a*embeddingCoeffs i k+b*embeddingCoeffs j k
    (∀ k, 0 ≤ c k) ∧ (∃ k, c k = 0) := by
  dsimp only
  constructor
  · intro k
    exact add_nonneg (mul_nonneg ha (by exact embeddingCoeffs_nonneg i k))
      (mul_nonneg hb (by exact embeddingCoeffs_nonneg j k))
  · obtain ⟨k,hi,hj⟩ := ray_missing (ray i) (ray j)
    exact ⟨k,by simp [embeddingCoeffs,hi,hj]⟩

end GridDimensions

namespace GridDimensions

theorem same_ray_gap {n : ℕ} {i j : Fin n} (h : ray i = ray j) (hij : i < j) :
    i.val+3 ≤ j.val := by
  have hm := congrArg Fin.val h
  change i.val % 3 = j.val % 3 at hm
  change i.val < j.val at hij
  omega

theorem layer_lt_of_same_ray {n : ℕ} {i j : Fin n} (h : ray i = ray j) (hij : i < j) :
    layer i < layer j := by
  have hh := same_ray_gap h hij
  change i.val / 3 < j.val / 3
  omega

theorem scale_lt_of_same_ray {n : ℕ} {i j : Fin n} (h : ray i = ray j) (hij : i < j) :
    scale j < scale i :=
  scale_lt (layer_lt_of_same_ray h hij)

theorem same_ray_of_weight_bounds {n : ℕ} {i j x : Fin n} (h : (chainGraph n).Adj i j)
    (hi : ray i = ray j) (hx : ray x = ray i)
    (hlo : min (scale i) (scale j) ≤ scale x) (hhi : scale x ≤ max (scale i) (scale j)) :
    x = i ∨ x = j := by
  have ord : ∀ {a b : Fin n}, (chainGraph n).Adj a b → a < b → ray a = ray b →
      ray x = ray a → scale b ≤ scale x → scale x ≤ scale a → x = a ∨ x = b := by
    intro a b hab hlt hr hxa h₁ h₂
    by_contra! he
    rcases lt_or_gt_of_ne he.1 with hxlt | halt
    · exact (not_lt_of_ge h₂) (scale_lt_of_same_ray hxa hxlt)
    rcases lt_or_gt_of_ne he.2 with hxlt | hblt
    · have h₃ := same_ray_gap hxa.symm halt
      have h₄ := same_ray_gap (hxa.trans hr) hxlt
      obtain ⟨_,_,hg⟩ := hab
      omega
    · exact (not_lt_of_ge h₁) (scale_lt_of_same_ray (hxa.trans hr).symm hblt)
  rcases lt_or_gt_of_ne h.ne with hl | hl
  · have hs := scale_lt_of_same_ray hi hl
    rw [min_eq_right hs.le] at hlo
    rw [max_eq_left hs.le] at hhi
    exact ord h hl hi hx hlo hhi
  · have hs := scale_lt_of_same_ray hi.symm hl
    rw [min_eq_left hs.le] at hlo
    rw [max_eq_right hs.le] at hhi
    exact (ord h.symm hl hi.symm (hx.trans hi) hlo hhi).symm

theorem mixed_coeff_positive {n : ℕ} {i j : Fin n} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : Fin 3) :
    0 < a * embeddingCoeffs i k + b * embeddingCoeffs j k ↔ k = ray i ∨ k = ray j := by
  constructor
  · intro h
    by_contra! hn
    simp [embeddingCoeffs, hn.1, hn.2] at h
  · rintro (hi | hj)
    · have h : embeddingCoeffs i k = scale i := if_pos hi
      rw [h]
      exact add_pos_of_pos_of_nonneg (mul_pos ha (scale_pos i))
        (mul_nonneg hb.le (embeddingCoeffs_nonneg j k))
    · have h : embeddingCoeffs j k = scale j := if_pos hj
      rw [h]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (embeddingCoeffs_nonneg i k))
        (mul_pos hb (scale_pos j))

theorem realization_no_vertex_on_edge {n : ℕ} {i j x : Fin n} (hadj : (chainGraph n).Adj i j)
    (hx : realization x ∈ segment ℝ (realization i) (realization j)) : x = i ∨ x = j := by
  obtain ⟨a,b,ha,hb,hs,he⟩ := hx
  rcases ha.eq_or_lt with ha | ha
  · right
    have hb' : b = 1 := by linarith
    apply realization_inj
    rw [← he, ← ha, hb', zero_smul, one_smul, zero_add]
  rcases hb.eq_or_lt with hb | hb
  · left
    have ha' : a = 1 := by linarith
    apply realization_inj
    rw [← he, ← hb, ha', zero_smul, one_smul, add_zero]
  obtain ⟨hpos,hzero⟩ := mix_coeffs i j ha.le hb.le
  obtain ⟨k,hkx,_⟩ := ray_missing (ray x) (ray x)
  have h := unique_coeffs hpos (embeddingCoeffs_nonneg x) hzero
    ⟨k,by simp [embeddingCoeffs,hkx]⟩ (by rw [coordsOfCoeffs_mix]; simpa only [coordsOfCoeffs_point] using he)
  have rayEq (k : Fin 3) (hk : k = ray i ∨ k = ray j) : k = ray x := by
    have ht := (mixed_coeff_positive ha hb k).mpr hk
    rw [congrFun h k] at ht
    by_contra hne
    simp [embeddingCoeffs, hne] at ht
  have hxi := (rayEq (ray i) (Or.inl rfl)).symm
  have hij := (rayEq (ray i) (Or.inl rfl)).trans (rayEq (ray j) (Or.inr rfl)).symm
  have hw := congrFun h (ray i)
  simp only [embeddingCoeffs, hxi, hij, ite_true] at hw
  have hm (L U : ℝ) (hLi : L ≤ scale i) (hLj : L ≤ scale j)
      (hiU : scale i ≤ U) (hjU : scale j ≤ U) : L ≤ scale x ∧ scale x ≤ U := by
    have ha₁ := mul_le_mul_of_nonneg_left hLi ha.le
    have hb₁ := mul_le_mul_of_nonneg_left hLj hb.le
    have ha₂ := mul_le_mul_of_nonneg_left hiU ha.le
    have hb₂ := mul_le_mul_of_nonneg_left hjU hb.le
    have hL : a * L + b * L = L := by linear_combination L * hs
    have hU : a * U + b * U = U := by linear_combination U * hs
    constructor
    · linarith only [hw,ha₁,hb₁,hL]
    · linarith only [hw,ha₂,hb₂,hU]
  obtain ⟨hl,hu⟩ := hm _ _ (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)
  exact same_ray_of_weight_bounds hadj hij hxi hl hu

end GridDimensions
