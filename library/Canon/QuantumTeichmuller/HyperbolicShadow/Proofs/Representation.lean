/-
Representations of the polynomial core as compatible families of irreducible representations.
-/
import Canon.Lemmas.QuantumTeichmuller.Shadow.CompatibleStep
import Canon.Lemmas.QuantumTorus.RootOfUnity.FlipRepresentation
import Canon.QuantumTeichmuller.CoreRepresentation
import Canon.QuantumTeichmuller.HyperbolicShadow

/-!
# Irreducible representations of the polynomial core, member by member

An irreducible finite-dimensional representation of the polynomial core at a root of unity of odd
order has irreducible members, since the members have one image, and its members take the values
of one another along the coordinate changes; conversely such a family is a representation of
the polynomial core.

## Main results

* `FareySet.CoreRepresentation.isIrreducible_member`: the members are irreducible.
* `FareySet.CoreRepresentation.takesValue_member`: they are compatible.
* `FareySet.CoreRepresentation.exists_of_takesValue`: the converse.
* `FareySet.CoreRepresentation.isCusped_iff`: the condition on the central elements by weights.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace FareySet

namespace CoreRepresentation

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
  {κ : kˣ} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {N : ℕ}

/-- The image of one member lies in that of any other. -/
theorem range_member_le (ρ : CoreRepresentation G p cusp ι κ V)
    (T T' : IdealTriangulation G p cusp ι) : (ρ.hom T').range ≤ (ρ.hom T).range := by
  obtain ⟨Θ, -, h⟩ := ρ.compatible
  have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
  refine range_le_of_forall_single _ _ fun i => ?_
  obtain ⟨P, Q, -, ⟨u, hu⟩, -, hval⟩ := h T T' i.1 i.2
  show ρ.hom T' (InnerChekhovFock.gen κ T' i.1 i.2) ∈ _
  rw [hval, ← hu, Ring.inverse_unit]
  exact mul_mem (AlgHom.mem_range_self _ _)
    (inverse_mem_of_mem _ (hu ▸ AlgHom.mem_range_self _ _))

/-- **The members of an irreducible representation are irreducible.** -/
theorem isIrreducible_member {ρ : CoreRepresentation G p cusp ι κ V} (hρ : ρ.IsIrreducible)
    (T : IdealTriangulation G p cusp ι) (W : Submodule k V)
    (hW : ∀ a, ∀ v ∈ W, ρ.hom T a v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine hρ.2 W fun T' X v hv => ?_
  obtain ⟨b, hb⟩ := ρ.range_member_le T T' (AlgHom.mem_range_self (ρ.hom T') X)
  rw [← hb]
  exact hW b v hv

/-- **The members take the values of one another.** -/
theorem takesValue_member [IsAlgClosed k] (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    {ρ : CoreRepresentation G p cusp ι κ V} (hρ : ρ.IsIrreducible)
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
    (hΘ : IsCoordinateChange κ Θ) (T T' : IdealTriangulation G p cusp ι)
    (a : T'.InnerChekhovFock k κ) :
    TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ.hom T)
      (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ.hom T' a) := by
  have : Nontrivial V := hρ.1
  obtain ⟨Θ', hΘ', h⟩ := ρ.compatible
  obtain rfl := hΘ'.unique hΘ
  have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
  have hcd := hasCentralDenominators_of_irreducible hκN hN (ρ.hom T)
    fun W hW => isIrreducible_member hρ T W hW
  refine takesValue_map_of_forall_single (j' := toFractionField κ T'.edgeFormInner)
    toFractionField_injective hcd (Θ' T T').toAlgHom (ρ.hom T') (fun i => ?_) a
  obtain ⟨P, Q, hQ0, hQu, hPQ, hval⟩ := h T T' i.1 i.2
  refine takesValue_of_mul_eq hcd (a := P) hQu ?_ ?_
  · show Θ' T T' (T'.innerFractionGen κ i.1 i.2) * _ = _
    rw [hPQ]
    exact inv_mul_cancel_right₀ (toFractionField_ne_zero hQ0) _
  · show ρ.hom T' (InnerChekhovFock.gen κ T' i.1 i.2) * _ = _
    rw [hval, mul_assoc, Ring.inverse_mul_cancel _ hQu, mul_one]

omit [FiniteDimensional k V] in
/-- **A compatible family of irreducible representations is an irreducible representation of
the polynomial core.** -/
theorem exists_of_takesValue [Nontrivial V]
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
    (hΘ : IsCoordinateChange κ Θ) (T₀ : IdealTriangulation G p cusp ι)
    (hom : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (hirr : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, hom T₀ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (h : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (hom T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (hom T' a)) :
    ∃ ρ : CoreRepresentation G p cusp ι κ V, ρ.hom = hom ∧ ρ.IsIrreducible := by
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, rfl, inferInstance,
    fun W hW => hirr W fun a v hv => hW T₀ a v hv⟩
  obtain ⟨a, z, -, hzu, hxa, hMa⟩ := h T T' (InnerChekhovFock.gen κ T' i hi)
  have hz0 : z ≠ 0 := fun h0 => hzu.ne_zero (by rw [h0, map_zero])
  refine ⟨a, z, hz0, hzu, ?_, ?_⟩
  · exact (eq_mul_inv_iff_mul_eq₀ (toFractionField_ne_zero hz0)).2 hxa
  · rw [← hMa, mul_assoc, Ring.mul_inverse_cancel _ hzu, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- A weight with the numbers of ends at a puncture is `cuspEndCount`. -/
theorem eq_cuspEndCount (T : IdealTriangulation G p cusp ι) (c : C) {K : ι → ℤ}
    [∀ a : C, Decidable (∃ g : G, g • c = a)]
    (hK : ∀ (a b : C) (i : ι), T.label s(a, b) = some i →
      K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) :
    K = fun i => (T.cuspEndCount c i : ℤ) := by
  funext i
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    rw [hK a b i hs, T.cuspEndCount_eq c hs]
    simp only [MulAction.mem_orbit_iff]
    push_cast
    congr 1

/-- Being cusped, by the weights of the punctures and the weight `1`. -/
theorem isCusped_iff [∀ (c a : C), Decidable (∃ g : G, g • c = a)] {q : ℂˣ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] (ρ : CoreRepresentation G p cusp ι q W) :
    ρ.IsCusped ↔ ∀ T : IdealTriangulation G p cusp ι,
      ρ.hom T (e q T.edgeFormInner 1) = 1 ∧
        ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
          K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
          ρ.hom T (e q T.edgeFormInner fun j => K j.1) = 1 := by
  refine forall_congr' fun T => ⟨fun h => ⟨h.2, fun c K hK => ?_⟩, fun h => ⟨fun c => ?_, h.1⟩⟩
  · rw [eq_cuspEndCount T c hK]
    exact h.1 c
  · refine h.2 c (fun i => (T.cuspEndCount c i : ℤ)) fun a b i hi => ?_
    rw [T.cuspEndCount_eq c hi]
    simp only [MulAction.mem_orbit_iff]
    push_cast
    congr 1

end CoreRepresentation

end FareySet
