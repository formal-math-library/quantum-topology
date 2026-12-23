/-
The combinatorial and algebraic clauses of the intertwiner invariant.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Centre
import Canon.Lemmas.QuantumTeichmuller.Projective.MappingClasses
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.Lemmas.Surface.PuncturedTriangulationCount
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Canon.QuantumTeichmuller.CuspElements

/-!
# Edges, coordinate changes and central elements

For a surface of type `(g, 0, k)`: the triangulations have `6 g + 3 k - 6` edges, the exponents
`σ i j` lie between `-2` and `2`, there is one family of coordinate changes, the elements `P` of
the punctures and `H` of the surface are central, correspond under the coordinate changes, and
`H ^ 2` is the product of the `P`.

## Main results

* `FareySet.IdealTriangulation.adjacency_mem_Icc`: the exponents.
* `FareySet.IdealTriangulation.commute_cuspFraction`, `commute_surfaceFraction`: centrality.
* `FareySet.IdealTriangulation.IsCoordinateChange.map_cuspFraction`, `map_surfaceFraction`.
* `FareySet.IdealTriangulation.surfaceFraction_mul_self`: the relation `H ^ 2 = ∏ P`.
* `QuantumTeichmuller.punctured_combinatorics`: all the clauses.
-/

open Skein Skein.QuantumTorus Surface.IdealRealization
open Surface (CornerGlued IsOfType)

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {g k : ℕ}

omit [Fintype ι] in
/-- The entries of the adjacency matrix of a surface without boundary lie between `-2` and
`2`. -/
theorem adjacency_mem_Icc (T : IdealTriangulation G p cusp ι) (hS : IsOfType S g 0 k)
    (a b : ι) : T.adjacency a b ∈ Set.Icc (-2 : ℤ) 2 := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  rw [h.adjacency_eq, Surface.edgeForm_apply]
  have htwo : ∀ c : ι, ∑ f, ∑ i : Fin 3, (if T₀.side f i = c then (1 : ℤ) else 0) = 2 := by
    intro c
    obtain ⟨f, i, rfl⟩ := T₀.side_surjective c
    have h1 := Surface.sum_ite_side_eq T₀.side_le_two h.not_isBoundarySide (f, i) fun _ => (1 : ℤ)
    rw [Fintype.sum_prod_type] at h1
    exact h1.trans (by norm_num)
  have hbound : ∀ c d : ι, ∑ f, ∑ i : Fin 3,
      (if T₀.side f (i + 1) = c ∧ T₀.side f i = d then (1 : ℤ) else 0) ∈ Set.Icc (0 : ℤ) 2 := by
    intro c d
    refine ⟨Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num,
      (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ => ?_).trans (htwo d).le⟩
    split_ifs <;> simp_all
  have h1 := hbound a b
  have h2 := hbound b a
  have key : ∑ f, ∑ i : Fin 3,
      ((Pi.single a (1 : ℤ) : ι → ℤ) (T₀.side f (i + 1)) *
          (Pi.single b (1 : ℤ) : ι → ℤ) (T₀.side f i) -
        (Pi.single a (1 : ℤ) : ι → ℤ) (T₀.side f i) *
          (Pi.single b (1 : ℤ) : ι → ℤ) (T₀.side f (i + 1))) =
      (∑ f, ∑ i : Fin 3, if T₀.side f (i + 1) = a ∧ T₀.side f i = b then (1 : ℤ) else 0) -
        ∑ f, ∑ i : Fin 3, if T₀.side f (i + 1) = b ∧ T₀.side f i = a then (1 : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.single_apply, ite_zero_mul_ite_zero, mul_one, and_comm]
  rw [key]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

omit [DecidableEq ι] in
/-- The numbers of ends at the punctures and the weight `1` are in the kernel of the edge
form. -/
theorem edgeForm_cuspEndCount_eq_zero (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) :
    (∀ (c : C) (l : ι → ℤ), T.edgeForm (fun i => (T.cuspEndCount c i : ℤ)) l = 0) ∧
      ∀ l : ι → ℤ, T.edgeForm 1 l = 0 := by
  classical
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, -, hiff⟩ := h.exists_vertexMap
  have : Finite (Quot (CornerGlued T₀.side)) :=
    Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot (CornerGlued T₀.side))
  obtain ⟨K, hK⟩ : ∃ K : Quot (CornerGlued T₀.side) → ι → ℤ, ∀ w (a b : C) (e : ι),
      T.label s(a, b) = some e →
        K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0) := by
    refine ⟨fun w e => Sym2.lift ⟨fun a b => (if vtx a = w then (1 : ℤ) else 0) +
      if vtx b = w then 1 else 0, fun _ _ => add_comm _ _⟩ (T.exists_label_eq e).choose,
      fun w a b e he => ?_⟩
    obtain ⟨a₀, ha₀⟩ := T.exists_smul_eq _ _ e he (T.exists_label_eq e).choose_spec
    have hv : ∀ x, vtx (a₀ • x) = vtx x := fun x => ((hiff x (a₀ • x)).2 ⟨a₀, rfl⟩).symm
    simp only [← ha₀, Sym2.map_mk, Sym2.lift_mk, hv]
  have hKs : ∀ w f j, K w (T₀.side f j) =
      (if Quot.mk (CornerGlued T₀.side) (f, j) = w then 1 else 0) +
        (if Quot.mk (CornerGlued T₀.side) (f, j + 1) = w then 1 else 0) :=
    h.ends_eq hvtx hK
  refine ⟨fun c l => ?_, fun l => ?_⟩
  · have hc : (fun i => (T.cuspEndCount c i : ℤ)) = K (vtx c) := by
      funext i
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ a b =>
        have key : ∀ x, x ∈ MulAction.orbit G c ↔ vtx x = vtx c := fun x =>
          ⟨fun hx => ((hiff c x).2 hx).symm, fun hx => (hiff c x).1 hx.symm⟩
        rw [T.cuspEndCount_eq c hs, hK _ a b i hs]
        simp only [key]
        push_cast
        rfl
    rw [hc, h.edgeForm_eq]
    exact Surface.edgeForm_vertexWeight_eq_zero (K := K) (by convert hKs) T₀.side_le_two
      h.not_isBoundarySide _ l
  · have h2 : (2 : ℤ) * T.edgeForm 1 l = 0 := by
      have := Surface.edgeForm_sum_vertexWeight_eq_zero (K := K) (by convert hKs) T₀.side_le_two
        h.not_isBoundarySide (fun _ => 1) l
      simp only [one_mul] at this
      rw [← this, h.edgeForm_eq, ← smul_eq_mul, ← AddMonoidHom.zsmul_apply, ← map_zsmul]
      congr 2
      funext e
      rw [Surface.sum_vertexWeight (K := K) (by convert hKs) T₀.side_surjective e]
      simp
    omega

variable {R : Type*} [CommRing R] [IsDomain R]

omit [DecidableEq ι] in
/-- A monomial whose weight pairs to zero with all weights commutes with every fraction. -/
theorem commute_toFractionField_e (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hin : ∀ i, T.IsInnerEdge i) {a : ι → ℤ} (ha : ∀ l, T.edgeForm a l = 0)
    (X : T.InnerFractionAlgebra R κ) :
    Commute (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner fun j => a j.1)) X := by
  have hform : ∀ b, T.edgeFormInner (fun j => a j.1) b = 0 := fun b => by
    rw [edgeFormInner_apply]
    have : T.innerExtend (fun j => a j.1) = a :=
      funext fun i => T.innerExtend_apply _ i (hin i)
    rw [this, ha]
  have hanti : ∀ b, T.edgeFormInner b (fun j => a j.1) = 0 := fun b => by
    have h1 : T.edgeFormInner b (fun j => a j.1) = -T.edgeFormInner (fun j => a j.1) b :=
      T.edgeForm_antisymm _ _
    rw [h1, hform, neg_zero]
  have htorus : ∀ P, Commute (e κ T.edgeFormInner fun j => a j.1) P := fun P => by
    have hgen : (AlgHom.id R (T.InnerChekhovFock R κ)) P = P := rfl
    suffices h : P ∈ Subalgebra.centralizer R {e κ T.edgeFormInner fun j => a j.1} by
      exact Subalgebra.mem_centralizer_iff R |>.1 h _ rfl
    have hmem : ∀ b, e κ T.edgeFormInner b ∈
        Subalgebra.centralizer R {e κ T.edgeFormInner fun j => a j.1} := fun b => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [e_mul_e_comm, hform, hanti, sub_zero, zpow_zero, Units.val_one, one_smul]
    let S' := Subalgebra.centralizer R {e κ T.edgeFormInner fun j => a j.1}
    let f : T.InnerChekhovFock R κ →ₐ[R] S' := QuantumTorus.lift
      (fun b => (⟨e κ T.edgeFormInner b, hmem b⟩ : S'))
      (fun b b' => Subtype.ext (e_mul_e _ _)) (Subtype.ext e_zero)
    have hf : S'.val.comp f = AlgHom.id R _ := QuantumTorus.algHom_ext fun b => by
      simp [f, QuantumTorus.lift_e]
    rw [← hgen, ← hf]
    exact (f P).2
  obtain ⟨P, Q, -, rfl⟩ := FractionField.exists_eq_mul_inv X
  exact ((htorus P).map _).mul_right ((htorus Q).map _).inv_right₀

/-- The element of a puncture is central. -/
theorem commute_cuspFraction (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) (c : C) (X : T.InnerFractionAlgebra R κ) :
    Commute (T.cuspFraction κ c) X :=
  T.commute_toFractionField_e κ (T.isInnerEdge_of_isOfType hS)
    ((T.edgeForm_cuspEndCount_eq_zero hS).1 c) X

/-- The element of the surface is central. -/
theorem commute_surfaceFraction (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) (X : T.InnerFractionAlgebra R κ) :
    Commute (T.surfaceFraction κ) X :=
  T.commute_toFractionField_e κ (T.isInnerEdge_of_isOfType hS) (a := 1)
    (T.edgeForm_cuspEndCount_eq_zero hS).2 X

section Transport

variable {κ : Rˣ} {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
  T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- A family of weights that follows re-indexings and diagonal exchanges gives monomials that
correspond under the coordinate changes. -/
theorem IsCoordinateChange.map_weight_fraction (hΘ : IsCoordinateChange κ Θ)
    (hin : ∀ (U : IdealTriangulation G p cusp ι) (i : ι), U.IsInnerEdge i)
    (K : IdealTriangulation G p cusp ι → ι → ℤ)
    (hKflip : ∀ (U U' : IdealTriangulation G p cusp ι) (i : ι), U.IsFlip U' i →
      U.flipMap i (K U') = K U ∧ U.edgeForm (K U) (Pi.single i 1) = 0)
    (hKre : ∀ (U : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      K (U.reindex α) h = K U (α h))
    (T T' : IdealTriangulation G p cusp ι) :
    Θ T T' (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner fun j => K T' j.1)) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner fun j => K T j.1) := by
  have := T.isFareyAction
  have hK0 : ∀ U h, ¬ IsInnerEdge U h → K U h = 0 := fun U h hh => absurd (hin U h) hh
  let M : ∀ U : IdealTriangulation G p cusp ι, U.InnerFractionAlgebra R κ := fun U =>
    toFractionField κ U.edgeFormInner (e κ U.edgeFormInner fun j => K U j.1)
  have hre : ∀ (U U' : IdealTriangulation G p cusp ι) (β : Equiv.Perm ι), U' = U.reindex β →
      Θ U U' (M U') = M U := by
    rintro U U' β rfl
    refine hΘ.map_monomial_of_reindex U β fun h => ?_
    rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), hKre]
  have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T U →
      Θ T U (M U) = M T := by
    intro U hU
    induction hU with
    | refl => exact hΘ.1 T _
    | @tail U U' _ hstep ih =>
      obtain ⟨i, hf⟩ := hstep
      obtain ⟨h1, h2⟩ := hKflip U U' i hf
      have hstep : Θ U U' (M U') = M U := by
        refine hΘ.map_monomial_of_flip hf ?_ ?_
        · rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), h1]
        · rw [innerExtend_comp_val _ (hK0 _), h2]
      rw [hΘ.2.1 T U U', hstep, ih]
  obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T T'
  show Θ T T' (M T') = M T
  rw [hΘ.2.1 T (T'.reindex α) T', hre (T'.reindex α) T' α⁻¹ (eq_reindex_inv_of_eq_reindex rfl)]
  exact hgen _ hpath

/-- The coordinate changes carry the element of a puncture of one triangulation to that of the
other. -/
theorem IsCoordinateChange.map_cuspFraction (hΘ : IsCoordinateChange κ Θ)
    (hS : IsOfType S g 0 k) (T T' : IdealTriangulation G p cusp ι) (c : C) :
    Θ T T' (T'.cuspFraction κ c) = T.cuspFraction κ c := by
  classical
  have := T.isFareyAction
  have hK : ∀ (U : IdealTriangulation G p cusp ι) (a b : C) (h : ι), U.label s(a, b) = some h →
      (U.cuspEndCount c h : ℤ) = (if a ∈ MulAction.orbit G c then 1 else 0) +
        (if b ∈ MulAction.orbit G c then 1 else 0) := fun U a b h hh => by
    rw [U.cuspEndCount_eq c hh]
    push_cast
    rfl
  refine hΘ.map_weight_fraction (fun U => U.isInnerEdge_of_isOfType hS)
    (fun U h => (U.cuspEndCount c h : ℤ))
    (fun U U' i hf => ⟨hf.flipMap_ends (hK U) (hK U'), hf.edgeForm_ends (hK U)⟩)
    (fun U α h => ?_) T T'
  obtain ⟨s, hs⟩ := U.exists_label_eq (α h)
  induction s using Sym2.ind with
  | _ a b => rw [hK _ a b h ((label_reindex_eq_some_iff U α _ h).2 hs), hK U a b (α h) hs]

/-- The coordinate changes carry the element of the surface of one triangulation to that of the
other. -/
theorem IsCoordinateChange.map_surfaceFraction (hΘ : IsCoordinateChange κ Θ)
    (hS : IsOfType S g 0 k) (T T' : IdealTriangulation G p cusp ι) :
    Θ T T' (T'.surfaceFraction κ) = T.surfaceFraction κ := by
  have := T.isFareyAction
  exact hΘ.map_weight_fraction (fun U => U.isInnerEdge_of_isOfType hS) (fun _ _ => 1)
    (fun U U' i hf => ⟨hf.flipMap_one, hf.edgeForm_one⟩) (fun _ _ _ => rfl) T T'

end Transport

omit [IsDomain R] in
/-- A product of monomials whose weights pair to zero is the monomial of the sum. -/
theorem prod_e_eq_e_sum {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} (κ : Rˣ) :
    ∀ {m : ℕ} (a : Fin m → Λ), (∀ i b, ω (a i) b = 0) →
      (List.ofFn fun i => e κ ω (a i)).prod = e κ ω (∑ i, a i)
  | 0, a, _ => by simp [e_zero]
  | m + 1, a, ha => by
    rw [List.ofFn_succ, List.prod_cons, prod_e_eq_e_sum κ (fun i => a i.succ) (fun i => ha _),
      e_mul_e, ha, zpow_zero, Units.val_one, one_smul, Fin.sum_univ_succ]

/-- `H ^ 2` is the product of the elements `P`, one cusp being taken in each orbit. -/
theorem surfaceFraction_mul_self (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) {m : ℕ} {v : Fin m → C}
    (hv : ∀ c : C, ∃! j, c ∈ MulAction.orbit G (v j)) :
    T.surfaceFraction κ * T.surfaceFraction κ =
      (List.ofFn fun j => T.cuspFraction κ (v j)).prod := by
  classical
  have hin := T.isInnerEdge_of_isOfType hS
  have hext : ∀ a : ι → ℤ, T.innerExtend (fun j => a j.1) = a := fun a =>
    funext fun i => T.innerExtend_apply _ i (hin i)
  have hzero : ∀ j b, T.edgeFormInner
      (fun i : {i : ι // T.IsInnerEdge i} => (T.cuspEndCount (v j) i.1 : ℤ)) b = 0 := fun j b => by
    rw [edgeFormInner_apply, hext fun i => (T.cuspEndCount (v j) i : ℤ)]
    exact (T.edgeForm_cuspEndCount_eq_zero hS).1 (v j) _
  have hone : T.edgeFormInner (fun _ => 1) (fun _ => 1) = 0 := by
    rw [edgeFormInner_apply, hext fun _ => 1]
    exact (T.edgeForm_cuspEndCount_eq_zero hS).2 _
  have hsum : (∑ j, fun i : {i : ι // T.IsInnerEdge i} => (T.cuspEndCount (v j) i.1 : ℤ)) =
      (fun _ => 1) + fun _ => 1 := by
    funext i
    obtain ⟨s, hs⟩ := T.exists_label_eq i.1
    induction s using Sym2.ind with
    | _ a b =>
      have key : ∀ x : C, ∑ j, (if x ∈ MulAction.orbit G (v j) then (1 : ℤ) else 0) = 1 := by
        intro x
        obtain ⟨j₀, hj₀, huniq⟩ := hv x
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hj₀]
        · exact fun j _ hj => if_neg fun hx => hj (huniq j hx)
        · exact fun h => absurd (Finset.mem_univ _) h
      simp only [Finset.sum_apply, T.cuspEndCount_eq _ hs, Pi.add_apply]
      push_cast
      rw [Finset.sum_add_distrib, key, key]
      norm_num
  have h1 : T.surfaceElement κ * T.surfaceElement κ =
      (List.ofFn fun j => T.cuspElement κ (v j)).prod := by
    unfold cuspElement surfaceElement
    rw [prod_e_eq_e_sum κ _ hzero, e_mul_e, hone, zpow_zero, Units.val_one, one_smul, hsum]
  refine ((map_mul (toFractionField κ T.edgeFormInner) _ _).symm.trans
    (congrArg _ h1)).trans ?_
  rw [map_list_prod, List.map_ofFn]
  rfl

end IdealTriangulation

end FareySet

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation
open scoped Manifold ContDiff

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {G C E : Type} [Group G]
  [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {π : E → S} {cusp : C → Filter E}

/-- **The combinatorial clauses of the intertwiner invariant.** -/
theorem punctured_combinatorics {ι₀ : S → Sbar} {g k n : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g k)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (q : ℂˣ) :
    n = 6 * g + 3 * k - 6 ∧
      (∀ (T : FareySet.IdealTriangulation G π cusp (Fin n)) (i j : Fin n),
        T.adjacency i j ∈ Set.Icc (-2 : ℤ) 2) ∧
      (∃! Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ) ∧
      (∀ Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ → ∀ (T T' : FareySet.IdealTriangulation G π cusp (Fin n)) (c : C),
          Θ T T' (T'.cuspFraction q c) = T.cuspFraction q c ∧
            Θ T T' (T'.surfaceFraction q) = T.surfaceFraction q) ∧
      ∃ v : Fin k → C, (∀ c : C, ∃! j, c ∈ MulAction.orbit G (v j)) ∧
        ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
          (∀ (c : C) (X : T.InnerFractionAlgebra ℂ q),
            Commute (T.cuspFraction q c) X ∧ Commute (T.surfaceFraction q) X) ∧
          T.surfaceFraction q * T.surfaceFraction q =
            (List.ofFn fun j => T.cuspFraction q (v j)).prod := by
  have hS' : Surface.IsOfType S g 0 k := hS.isOfType
  refine ⟨?_, fun T i j => T.adjacency_mem_Icc hS' i j, ?_, fun Θ hΘ T T' c =>
    ⟨hΘ.map_cuspFraction hS' T T' c, hΘ.map_surfaceFraction hS' T T'⟩, ?_⟩
  · have := T₀.card_edges_add_six_of_isOfType hS'
    rw [Nat.card_fin] at this
    omega
  · obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G π cusp (Fin n) ℂ q
    exact ⟨Θ, hΘ, fun Θ' hΘ' => hΘ'.unique hΘ⟩
  · obtain ⟨v, hv⟩ := T₀.exists_puncture_representatives hS
    exact ⟨v, hv, fun T => ⟨fun c X => ⟨T.commute_cuspFraction q hS' c X,
      T.commute_surfaceFraction q hS' X⟩, T.surfaceFraction_mul_self q hS' hv⟩⟩

end QuantumTeichmuller
