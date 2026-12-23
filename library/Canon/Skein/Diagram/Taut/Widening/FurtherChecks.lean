import Canon.Skein.Diagram.Taut
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

open Set

namespace CurveDiagram

section Avoid

variable {S : Type*} [TopologicalSpace S] {P : Finset S}

/-- Two paths in `S \ P` that run through the same points of `S` are equal.
Catalogue: qt-def-weak-k-chain. -/
theorem path_eq_of_val {x y : {z : S // z ∉ P}} {q q' : Path x y}
    (h : ∀ t, (q t : S) = q' t) : q = q' :=
  Path.ext (funext fun t ↦ Subtype.ext (h t))

/-- A path of `S` that avoids `P` is the trace of a path of `S \ P` between any lifts of its ends.
Catalogue: qt-def-weak-k-chain. -/
theorem exists_lift {x y : S} (γ : Path x y) (hγ : ∀ t, γ t ∉ P) (x' y' : {z : S // z ∉ P})
    (hx : (x' : S) = x) (hy : (y' : S) = y) : ∃ q : Path x' y', ∀ t, (q t : S) = γ t :=
  ⟨{ toFun := fun t ↦ ⟨γ t, hγ t⟩
     continuous_toFun := γ.continuous.subtype_mk _
     source' := Subtype.ext (by simp [hx])
     target' := Subtype.ext (by simp [hy]) }, fun _ ↦ rfl⟩

/-- Traces of paths of `S \ P` concatenate.
Catalogue: qt-def-weak-k-chain. -/
theorem val_trans_apply {x y z : S} {γ : Path x y} {γ' : Path y z}
    {x' y' z' : {w : S // w ∉ P}} {q : Path x' y'} {q' : Path y' z'}
    (h : ∀ t, (q t : S) = γ t) (h' : ∀ t, (q' t : S) = γ' t) (t : unitInterval) :
    ((q.trans q') t : S) = γ.trans γ' t := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- A point of a path lies in the range of any concatenation in which the path takes part.
Catalogue: qt-def-weak-k-chain. -/
theorem notMem_of_trans_left {x y z : S} {γ : Path x y} {γ' : Path y z}
    (h : ∀ t, (γ.trans γ') t ∉ P) (t : unitInterval) : γ t ∉ P := by
  obtain ⟨u, hu⟩ : γ t ∈ range (γ.trans γ') := by
    rw [Path.trans_range]
    exact Or.inl ⟨t, rfl⟩
  rw [← hu]
  exact h u

/-- The second path of a concatenation that avoids `P` avoids `P`.
Catalogue: qt-def-weak-k-chain. -/
theorem notMem_of_trans_right {x y z : S} {γ : Path x y} {γ' : Path y z}
    (h : ∀ t, (γ.trans γ') t ∉ P) (t : unitInterval) : γ' t ∉ P := by
  obtain ⟨u, hu⟩ : γ' t ∈ range (γ.trans γ') := by
    rw [Path.trans_range]
    exact Or.inr ⟨t, rfl⟩
  rw [← hu]
  exact h u

/-- A concatenation of two paths that avoid `P` avoids `P`.
Catalogue: qt-def-weak-k-chain. -/
theorem notMem_trans {x y z : S} {γ : Path x y} {γ' : Path y z} (h : ∀ t, γ t ∉ P)
    (h' : ∀ t, γ' t ∉ P) (t : unitInterval) : (γ.trans γ') t ∉ P := by
  have hmem : (γ.trans γ') t ∈ range (γ.trans γ') := ⟨t, rfl⟩
  rw [Path.trans_range] at hmem
  rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]
    exact h u
  · rw [← hu]
    exact h' u

/-- A homotopy that avoids `P` ends at a path that avoids `P`.
Catalogue: qt-def-weak-k-chain. -/
theorem notMem_of_homotopy_target {x y : S} {γ γ' : Path x y} (F : γ.Homotopy γ')
    (hF : ∀ z, F z ∉ P) (t : unitInterval) : γ' t ∉ P := by
  simpa using hF (1, t)

/-- A homotopy that avoids `P` starts at a path that avoids `P`.
Catalogue: qt-def-weak-k-chain. -/
theorem notMem_of_homotopy_source {x y : S} {γ γ' : Path x y} (F : γ.Homotopy γ')
    (hF : ∀ z, F z ∉ P) (t : unitInterval) : γ t ∉ P := by
  simpa using hF (0, t)

/-- A homotopy of paths of `S` that avoids `P` gives a homotopy in `S \ P` of any two paths with
those traces.
Catalogue: qt-def-weak-k-chain. -/
theorem homotopic_of_homotopy {x y : S} {γ γ' : Path x y} (F : γ.Homotopy γ')
    (hF : ∀ z, F z ∉ P) {x' y' : {z : S // z ∉ P}} {q q' : Path x' y'}
    (h : ∀ t, (q t : S) = γ t) (h' : ∀ t, (q' t : S) = γ' t) : q.Homotopic q' := by
  have hx : (x' : S) = x := by simpa using h 0
  have hy : (y' : S) = y := by simpa using h 1
  refine ⟨{ toFun := fun z ↦ ⟨F z, hF z⟩
            continuous_toFun := F.continuous.subtype_mk _
            map_zero_left := fun t ↦ Subtype.ext (by simp [h])
            map_one_left := fun t ↦ Subtype.ext (by simp [h'])
            prop' := ?_ }⟩
  intro t u hu
  rcases hu with hu | hu
  · subst hu
    apply Subtype.ext
    simp [hx]
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    apply Subtype.ext
    simp [hy]

/-- A homotopy in `S \ P` of two lifted paths gives a homotopy of their traces that avoids `P`.
Catalogue: qt-def-weak-k-chain. -/
theorem exists_homotopy_of_homotopic {x y : S} {hx : x ∉ P} {hy : y ∉ P} {γ γ' : Path x y}
    {q q' : Path (⟨x, hx⟩ : {z : S // z ∉ P}) ⟨y, hy⟩} (h : ∀ t, (q t : S) = γ t)
    (h' : ∀ t, (q' t : S) = γ' t) (H : q.Homotopic q') :
    ∃ F : γ.Homotopy γ', ∀ z, F z ∉ P := by
  obtain ⟨G⟩ := H
  have e : q.map continuous_subtype_val = γ := Path.ext (funext h)
  have e' : q'.map continuous_subtype_val = γ' := Path.ext (funext h')
  exact ⟨(G.map ⟨Subtype.val, continuous_subtype_val⟩).cast e e', fun z ↦ (G z).2⟩

/-- Two paths of `S \ P` with the same ends that run along `f : ℝ → S` over parameter paths with
the same ends, inside a convex set where `f` avoids `P`, are homotopic in `S \ P`.
Catalogue: qt-def-weak-k-chain. -/
theorem homotopic_of_param {J : Set ℝ} (hJ : Convex ℝ J) (f : C(ℝ, S)) (hf : ∀ r ∈ J, f r ∉ P)
    {s t : ℝ} (ρ ρ' : Path s t) (hρ : ∀ τ, ρ τ ∈ J) (hρ' : ∀ τ, ρ' τ ∈ J)
    {x y : {z : S // z ∉ P}} {q q' : Path x y} (h : ∀ τ, (q τ : S) = f (ρ τ))
    (h' : ∀ τ, (q' τ : S) = f (ρ' τ)) : q.Homotopic q' := by
  have hs : s ∈ J := by simpa using hρ 0
  have ht : t ∈ J := by simpa using hρ 1
  have : ContractibleSpace J := hJ.contractibleSpace ⟨s, hs⟩
  let g : C(J, {z : S // z ∉ P}) := ⟨fun r ↦ ⟨f r, hf r r.2⟩, by fun_prop⟩
  let ρJ : Path (⟨s, hs⟩ : J) ⟨t, ht⟩ :=
    { toFun := fun τ ↦ ⟨ρ τ, hρ τ⟩
      continuous_toFun := ρ.continuous.subtype_mk _
      source' := Subtype.ext ρ.source
      target' := Subtype.ext ρ.target }
  let ρJ' : Path (⟨s, hs⟩ : J) ⟨t, ht⟩ :=
    { toFun := fun τ ↦ ⟨ρ' τ, hρ' τ⟩
      continuous_toFun := ρ'.continuous.subtype_mk _
      source' := Subtype.ext ρ'.source
      target' := Subtype.ext ρ'.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ρJ ρJ'
  have hx : x = g ⟨s, hs⟩ := Subtype.ext (show (x : S) = f s by simpa using h 0)
  have hy : y = g ⟨t, ht⟩ := Subtype.ext (show (y : S) = f t by simpa using h 1)
  have e : q = (ρJ.map g.continuous).cast hx hy := path_eq_of_val fun τ ↦ h τ
  have e' : q' = (ρJ'.map g.continuous).cast hx hy := path_eq_of_val fun τ ↦ h' τ
  rw [e, e']
  exact ⟨(H.map g).pathCast hx hy⟩

/-- If a loop is conjugate in `S \ P` to another by a path that avoids `P`, one is null-homotopic
in `S \ P` exactly when the other is.
Catalogue: qt-def-weak-k-chain. -/
theorem null_iff_of_conj {x y : S} {γ : Path x x} {γ' : Path y y} (δ : Path x y)
    (hδ : ∀ t, δ t ∉ P) (F : γ.Homotopy (δ.trans (γ'.trans δ.symm))) (hF : ∀ z, F z ∉ P) :
    (∃ G : γ.Homotopy (Path.refl x), ∀ z, G z ∉ P) ↔
      ∃ G : γ'.Homotopy (Path.refl y), ∀ z, G z ∉ P := by
  have hx : x ∉ P := by simpa using hδ 0
  have hy : y ∉ P := by simpa using hδ 1
  have hγ := notMem_of_homotopy_source F hF
  have hγ' := notMem_of_trans_left (notMem_of_trans_right (notMem_of_homotopy_target F hF))
  obtain ⟨ℓ, hℓ⟩ := exists_lift γ hγ ⟨x, hx⟩ ⟨x, hx⟩ rfl rfl
  obtain ⟨ℓ', hℓ'⟩ := exists_lift γ' hγ' ⟨y, hy⟩ ⟨y, hy⟩ rfl rfl
  obtain ⟨d, hd⟩ := exists_lift δ hδ ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
  have e := Path.Homotopic.Quotient.eq.2
    (homotopic_of_homotopy F hF hℓ (val_trans_apply hd (val_trans_apply hℓ'
      (show ∀ t, (d.symm t : S) = δ.symm t from fun t ↦ hd (unitInterval.symm t)))))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
  constructor
  · rintro ⟨G, hG⟩
    have e0 := Path.Homotopic.Quotient.eq.2
      (homotopic_of_homotopy G hG hℓ (q' := Path.refl _) fun _ ↦ rfl)
    refine exists_homotopy_of_homotopic hℓ' (q' := Path.refl _) (fun _ ↦ rfl)
      (Path.Homotopic.Quotient.eq.1 ?_)
    rw [e, Path.Homotopic.Quotient.mk_refl] at e0
    rw [Path.Homotopic.Quotient.mk_refl]
    calc Path.Homotopic.Quotient.mk ℓ'
        = ((Path.Homotopic.Quotient.mk d).symm.trans (Path.Homotopic.Quotient.mk d)).trans
            ((Path.Homotopic.Quotient.mk ℓ').trans
              ((Path.Homotopic.Quotient.mk d).symm.trans (Path.Homotopic.Quotient.mk d))) := by
          simp
      _ = (Path.Homotopic.Quotient.mk d).symm.trans ((Path.Homotopic.Quotient.refl _).trans
            (Path.Homotopic.Quotient.mk d)) := by
          rw [← e0]
          simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by simp
  · rintro ⟨G, hG⟩
    have e0 := Path.Homotopic.Quotient.eq.2
      (homotopic_of_homotopy G hG hℓ' (q' := Path.refl _) fun _ ↦ rfl)
    refine exists_homotopy_of_homotopic hℓ (q' := Path.refl _) (fun _ ↦ rfl)
      (Path.Homotopic.Quotient.eq.1 ?_)
    rw [Path.Homotopic.Quotient.mk_refl] at e0
    rw [e, e0, Path.Homotopic.Quotient.mk_refl]
    simp

/-- A homotopy that avoids `P` from `γ` to `α γ' β` gives one from `γ'` to `α⁻¹ γ β⁻¹`.
Catalogue: qt-def-weak-k-chain. -/
theorem exists_homotopy_reverse {u v u' v' : S} {γ : Path u v} {α : Path u u'}
    {γ' : Path u' v'} {β : Path v' v} (F : γ.Homotopy (α.trans (γ'.trans β)))
    (hF : ∀ z, F z ∉ P) : ∃ G : γ'.Homotopy (α.symm.trans (γ.trans β.symm)), ∀ z, G z ∉ P := by
  have hγ := notMem_of_homotopy_source F hF
  have h1 := notMem_of_homotopy_target F hF
  have hα := notMem_of_trans_left h1
  have hγ' := notMem_of_trans_left (notMem_of_trans_right h1)
  have hβ := notMem_of_trans_right (notMem_of_trans_right h1)
  have hu : u ∉ P := by simpa using hα 0
  have hu' : u' ∉ P := by simpa using hα 1
  have hv : v ∉ P := by simpa using hβ 1
  have hv' : v' ∉ P := by simpa using hβ 0
  obtain ⟨ℓ, hℓ⟩ := exists_lift γ hγ ⟨u, hu⟩ ⟨v, hv⟩ rfl rfl
  obtain ⟨ℓ', hℓ'⟩ := exists_lift γ' hγ' ⟨u', hu'⟩ ⟨v', hv'⟩ rfl rfl
  obtain ⟨a, ha⟩ := exists_lift α hα ⟨u, hu⟩ ⟨u', hu'⟩ rfl rfl
  obtain ⟨b, hb⟩ := exists_lift β hβ ⟨v', hv'⟩ ⟨v, hv⟩ rfl rfl
  have e := Path.Homotopic.Quotient.eq.2
    (homotopic_of_homotopy F hF hℓ (val_trans_apply ha (val_trans_apply hℓ' hb)))
  refine exists_homotopy_of_homotopic hℓ'
    (val_trans_apply (show ∀ t, (a.symm t : S) = α.symm t from fun t ↦ ha (unitInterval.symm t))
      (val_trans_apply hℓ
        (show ∀ t, (b.symm t : S) = β.symm t from fun t ↦ hb (unitInterval.symm t))))
    (Path.Homotopic.Quotient.eq.1 ?_)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e ⊢
  rw [e]
  calc Path.Homotopic.Quotient.mk ℓ'
      = ((Path.Homotopic.Quotient.mk a).symm.trans (Path.Homotopic.Quotient.mk a)).trans
          ((Path.Homotopic.Quotient.mk ℓ').trans
            ((Path.Homotopic.Quotient.mk b).trans (Path.Homotopic.Quotient.mk b).symm)) := by
        simp
    _ = _ := by simp only [Path.Homotopic.Quotient.trans_assoc]

end Avoid

section Concat

variable {Y : Type*} [TopologicalSpace Y]

/-- Each path of a family runs inside its concatenation.
Catalogue: qt-def-weak-k-chain. -/
theorem range_subset_range_concat {n : ℕ} (p : Fin (n + 1) → Y)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) (k : Fin n) :
    range (F k) ⊆ range (Path.concat p F) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have h : range (Path.concat p F) =
        range (Path.concat (p ∘ Fin.castSucc) fun k ↦ F k.castSucc) ∪ range (F (Fin.last n)) := by
      rw [Path.concat_succ]
      exact Path.trans_range _ _
    rw [h]
    induction k using Fin.lastCases with
    | last => exact subset_union_right
    | cast k => exact (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc) k).trans subset_union_left

/-- Telescoping: if each path of one family is conjugate, up to homotopy, to the matching path of
another by connecting paths `δ k`, then so are the concatenations, by `δ 0` and `δ n`.
Catalogue: qt-def-weak-k-chain. -/
theorem mk_concat_eq_conj {n : ℕ} (p p' : Fin (n + 1) → Y)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (G : (k : Fin n) → Path (p' k.castSucc) (p' k.succ)) (δ : ∀ k, Path (p k) (p' k))
    (h : ∀ k, Path.Homotopic.Quotient.mk (F k) =
      (Path.Homotopic.Quotient.mk (δ k.castSucc)).trans
        ((Path.Homotopic.Quotient.mk (G k)).trans (Path.Homotopic.Quotient.mk (δ k.succ)).symm)) :
    Path.Homotopic.Quotient.mk (Path.concat p F) =
      (Path.Homotopic.Quotient.mk (δ 0)).trans
        ((Path.Homotopic.Quotient.mk (Path.concat p' G)).trans
          (Path.Homotopic.Quotient.mk (δ (Fin.last n))).symm) := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.concat_zero, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.Quotient.trans_symm _).symm
  | succ n ih =>
    have e1 : Path.Homotopic.Quotient.mk (Path.concat p F) =
        (Path.Homotopic.Quotient.mk (Path.concat (p ∘ Fin.castSucc) fun k ↦ F k.castSucc)).trans
          (Path.Homotopic.Quotient.mk (F (Fin.last n))) :=
      congrArg Path.Homotopic.Quotient.mk (Path.concat_succ p F)
    have e2 : Path.Homotopic.Quotient.mk (Path.concat p' G) =
        (Path.Homotopic.Quotient.mk (Path.concat (p' ∘ Fin.castSucc) fun k ↦ G k.castSucc)).trans
          (Path.Homotopic.Quotient.mk (G (Fin.last n))) :=
      congrArg Path.Homotopic.Quotient.mk (Path.concat_succ p' G)
    rw [e1, e2,
      ih (p ∘ Fin.castSucc) (p' ∘ Fin.castSucc) (fun k ↦ F k.castSucc) (fun k ↦ G k.castSucc)
        (fun k ↦ δ k.castSucc) (fun k ↦ h k.castSucc), h (Fin.last n)]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm
      (Path.Homotopic.Quotient.mk _), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
    exact congrArg ((Path.Homotopic.Quotient.mk (δ 0)).trans ·)
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

end Concat

/-- Traces of concatenations in `S \ P`: the concatenation of lifts is a lift of the
concatenation.
Catalogue: qt-def-weak-k-chain. -/
theorem val_concat_apply {S : Type*} [TopologicalSpace S] {P : Finset S} {n : ℕ}
    {p : Fin (n + 1) → S} {F : (k : Fin n) → Path (p k.castSucc) (p k.succ)}
    {p' : Fin (n + 1) → {z : S // z ∉ P}} {F' : (k : Fin n) → Path (p' k.castSucc) (p' k.succ)}
    (hp : ∀ k, (p' k : S) = p k) (h : ∀ k t, (F' k t : S) = F k t) :
    ∀ t, (Path.concat p' F' t : S) = Path.concat p F t := by
  induction n with
  | zero =>
    intro t
    rw [Path.concat_zero, Path.concat_zero]
    exact hp 0
  | succ n ih =>
    rw [Path.concat_succ, Path.concat_succ]
    exact val_trans_apply (ih (fun k ↦ hp _) (fun k ↦ h k.castSucc)) (h (Fin.last n))

/-- A parameter path in `ℝ` from `s` to `t` at constant speed.
Catalogue: qt-def-weak-k-chain. -/
theorem exists_param_path (s t : ℝ) : ∃ ρ : Path s t, ∀ τ, ρ τ = s + τ * (t - s) :=
  ⟨{ toFun := fun τ ↦ s + τ * (t - s)
     continuous_toFun := by fun_prop
     source' := by simp
     target' := by simp }, fun _ ↦ rfl⟩

/-- The constant-speed parameter path from `s` to `t` stays between `s` and `t`.
Catalogue: qt-def-weak-k-chain. -/
theorem param_mem_uIcc (s t : ℝ) (τ : unitInterval) : s + τ * (t - s) ∈ uIcc s t := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨τ, ⟨τ.2.1, τ.2.2⟩, rfl⟩

/-- Three parameter intervals chained end to start form a convex set.
Catalogue: qt-def-weak-k-chain. -/
theorem convex_uIcc_union_three (a b c d : ℝ) : Convex ℝ (uIcc a b ∪ uIcc b c ∪ uIcc c d) := by
  rw [Real.convex_iff_isPreconnected]
  exact IsPreconnected.union c (Or.inr right_mem_uIcc) left_mem_uIcc
    (IsPreconnected.union b right_mem_uIcc left_mem_uIcc isPreconnected_uIcc isPreconnected_uIcc)
    isPreconnected_uIcc

/-- Two chained constant-speed parameter paths inside a convex set stay inside it.
Catalogue: qt-def-weak-k-chain. -/
theorem param_trans_mem {J : Set ℝ} (hJ : Convex ℝ J) {s t u : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hu : u ∈ J) {ρ₁ : Path s t} {ρ₂ : Path t u} (h₁ : ∀ τ, ρ₁ τ = s + τ * (t - s))
    (h₂ : ∀ τ, ρ₂ τ = t + τ * (u - t)) (τ : unitInterval) : (ρ₁.trans ρ₂) τ ∈ J := by
  have hJ' := convex_iff_ordConnected.1 hJ
  rw [Path.trans_apply]
  split_ifs
  · rw [h₁]
    exact hJ'.uIcc_subset hs ht (param_mem_uIcc _ _ _)
  · rw [h₂]
    exact hJ'.uIcc_subset ht hu (param_mem_uIcc _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

namespace WeakChain

/-- The index `k mod (m + 1)` of a start of a piece of `H°` is `k`.
Catalogue: qt-def-weak-k-chain. -/
theorem idx_castSucc {m : ℕ} (k : Fin (m + 1)) :
    (⟨(k.castSucc : ℕ) % (m + 1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m + 1)) = k :=
  Fin.ext (by simp [Nat.mod_eq_of_lt k.2])

/-- The index `(k + 1) mod (m + 1)` of an end of a piece of `H°` is the next index.
Catalogue: qt-def-weak-k-chain. -/
theorem idx_succ {m : ℕ} (k : Fin (m + 1)) :
    (⟨(k.succ : ℕ) % (m + 1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m + 1)) = finRotate (m + 1) k := by
  rw [finRotate_apply]
  ext
  simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Fin.val_succ, Nat.add_mod_mod]

end WeakChain

end CurveDiagram
