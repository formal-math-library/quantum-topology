import Canon.DouglasReutter.Invariant
import Canon.Lemmas.Links2.DouglasReutter.BasisIndependence
import Canon.Published2.DouglasReutter.RelativeStateSum
import Canon.Published2.DouglasReutter.Representatives.Sanity
import Canon.Published2.DouglasReutter.Weight.Sanity

/-!
# Tests for the state sum with boundary

* It does not depend on the bases of the associator state spaces.
* It is one when all labels are fixed, and the 10j symbol for a 4-simplex relative to its boundary.
* Without boundary, and with the representatives of a simplicial skeleton, it is the state sum of
  Douglas and Reutter.
-/

namespace Published2.DouglasReutter.RelativeStateSumSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

section Bases

variable {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}

/-- The state sum with boundary is the same with any bases of the spaces `V⁺(Γ, κ)` and their dual
families in the spaces `V⁻(Γ, κ)`. -/
theorem relativeStateSum_eq_of_dual (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K L) (Γ₀ : State M L) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ)
    (e : ∀ (Γ : State M K) (κ : K.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M K) (κ : K.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (he : ∀ (Γ : State M K) κ i j,
      Γ.pairing h S κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    relativeStateSum h S ω oK hK Γ₀ x y =
      ∑ᶠ Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀},
        ∑ᶠ c : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
            Fin (Module.finrank k (Γ.1.AssocSpace true κ.1)),
          ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces}, weight h S oK Γ.1
            (glue hK.le (Γ.2.2.symm ▸ x) fun κ => e Γ.1 κ.1 (c κ))
            (glue hK.le (Γ.2.2.symm ▸ y) fun κ => e' Γ.1 κ.1 (c κ)) s.1 :=
  finsum_congr fun Γ => finsum_finprod_weight_eq h S oK Γ.1 hK _ _ (fun κ => posBasis h Γ.1 κ.1)
    (fun κ => e Γ.1 κ.1) (fun κ => dualVector h S Γ.1 κ.1) (fun κ => e' Γ.1 κ.1)
    (fun κ => pairing_dualVector h S Γ.1 κ.1) fun κ => he Γ.1 κ.1

end Bases

section Values

variable {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}

/-- Value. If all labels are fixed, then the state sum with boundary is one for the states with
chosen labels and zero for the others. -/
theorem relativeStateSum_self (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K K) (Γ : State M K) (x : ∀ κ, Γ.AssocSpace true κ)
    (y : ∀ κ, Γ.AssocSpace false κ) [Decidable (ω.Contains Γ)] :
    relativeStateSum h S ω oK hK Γ x y = if ω.Contains Γ then 1 else 0 := by
  have hκ : IsEmpty {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ K.faces} :=
    ⟨fun κ => κ.2 (OrdSimplex.support_mem _)⟩
  have hs : IsEmpty {s : OrdSimplex K // s.support ∉ K.faces} := ⟨fun s => s.2 s.1.support_mem⟩
  unfold relativeStateSum
  split_ifs with hΓ
  · let _ : Unique {Γ' : State M K // ω.Contains Γ' ∧ restrict Γ' hK.le = Γ} :=
      ⟨⟨⟨Γ, hΓ, rfl⟩⟩, fun Γ' => Subtype.ext Γ'.2.2⟩
    rw [finsum_unique, finsum_unique, finprod_of_isEmpty]
  · have : IsEmpty {Γ' : State M K // ω.Contains Γ' ∧ restrict Γ' hK.le = Γ} :=
      ⟨fun Γ' => hΓ (Γ'.2.2 ▸ Γ'.2.1)⟩
    exact finsum_of_isEmpty _

/-- A state is determined by its restriction to a subcomplex with the same edges and triangles. -/
theorem restrict_injective (hL : L ≤ K)
    (he : ∀ e : K.OrdEdge, (OrdSimplex.edge e).support ∈ L.faces)
    (ht : ∀ t : K.OrdTriangle, (OrdSimplex.triangle t).support ∈ L.faces) :
    Function.Injective fun Γ : State M K => restrict Γ hL := by
  rintro ⟨o, f, _, _⟩ ⟨o', f', _, _⟩ hΓ
  have h1 := State.mk.inj hΓ
  obtain rfl : o = o' := funext fun e => congrFun h1.1 ⟨e.1, e.2.1, he e⟩
  obtain rfl : f = f' := funext fun t => congrFun (eq_of_heq h1.2) ⟨t.1, t.2.1, t.2.2.1, ht t⟩
  rfl

/-- Value. If all simplices but one 4-simplex `μ` lie in the subcomplex with fixed labels, as for a
4-simplex with its boundary, then the state sum with boundary is the 10j symbol of `μ`. -/
theorem relativeStateSum_fourSimplex (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K L) (μ : K.OrdFourSimplex)
    (hμ : ∀ s : OrdSimplex K, s.support ∉ L.faces ↔ s = .fourSimplex μ) (Γ : State M K)
    (hΓ : ω.Contains Γ) (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    relativeStateSum h S ω oK hK (restrict Γ hK.le)
      (fun κ => x ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hK.le κ.2.2.2.2⟩)
      (fun κ => y ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hK.le κ.2.2.2.2⟩) =
      if oK.toFun (fun i => Finsupp.single (μ.toFun i) 1) = 1 then
        Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1) (x μ.face2) (y μ.face3) (x μ.face4)
      else
        Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1) (y μ.face2) (x μ.face3) (y μ.face4) := by
  have hmem : ∀ s : OrdSimplex K, s ≠ .fourSimplex μ → s.support ∈ L.faces := fun s hs =>
    not_not.1 fun h => hs ((hμ s).1 h)
  let _ : Unique {Γ' : State M K // ω.Contains Γ' ∧ restrict Γ' hK.le = restrict Γ hK.le} :=
    ⟨⟨⟨Γ, hΓ, rfl⟩⟩, fun Γ' => Subtype.ext (restrict_injective hK.le (fun _ => hmem _ (by simp))
      (fun _ => hmem _ (by simp)) Γ'.2.2)⟩
  have hκ : IsEmpty {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces} :=
    ⟨fun κ => κ.2 (hmem _ (by simp))⟩
  let _ : Unique {s : OrdSimplex K // s.support ∉ L.faces} :=
    ⟨⟨⟨.fourSimplex μ, (hμ _).2 rfl⟩⟩, fun s => Subtype.ext ((hμ _).1 s.2)⟩
  have hglue : ∀ {s : Bool} (z : ∀ κ, Γ.AssocSpace s κ) e, glue hK.le
      (fun κ => z ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hK.le κ.2.2.2.2⟩) e = z := fun z e =>
    funext fun κ => glue_of_mem _ _ (hmem _ (by simp))
  unfold relativeStateSum
  rw [finsum_unique, finsum_unique, finprod_unique]
  exact congrArg₂ (fun x y => weight h S oK Γ x y (.fourSimplex μ)) (hglue x _) (hglue y _)

end Values

section Closed

variable {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The empty complex has one state. -/
theorem subsingleton_state_bot : Subsingleton (State M (⊥ : PreAbstractSimplicialComplex V)) := by
  have : IsEmpty (⊥ : PreAbstractSimplicialComplex V).OrdEdge := ⟨fun e => e.2.2⟩
  have : IsEmpty (⊥ : PreAbstractSimplicialComplex V).OrdTriangle := ⟨fun e => e.2.2.2⟩
  refine ⟨fun Γ Γ' => ?_⟩
  obtain ⟨o, f, ho, hf⟩ := Γ
  obtain ⟨o', f', ho', hf'⟩ := Γ'
  obtain rfl : o = o' := funext fun e => isEmptyElim e
  obtain rfl : f = f' := funext fun e => isEmptyElim e
  rfl

/-- Without boundary the sum runs over all complete states, and the product over all simplices. -/
theorem relativeStateSum_bot (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K ⊥) (Γ₀ : State M ⊥) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ) :
    relativeStateSum h S ω oK hK Γ₀ x y =
      ∑ᶠ Γ : {Γ : State M K // ω.Contains Γ},
        ∑ᶠ c : ∀ κ : K.OrdTetrahedron, Fin (Module.finrank k (Γ.1.AssocSpace true κ)),
          ∏ᶠ s, weight h S oK Γ.1 (fun κ => posBasis h Γ.1 κ (c κ))
            (fun κ => dualVector h S Γ.1 κ (c κ)) s := by
  have := subsingleton_state_bot (M := M) (V := V)
  let e : {Γ : State M K // ω.Contains Γ ∧ restrict Γ bot_le = Γ₀} ≃
      {Γ : State M K // ω.Contains Γ} :=
    Equiv.subtypeEquivRight fun Γ => and_iff_left (Subsingleton.elim _ _)
  unfold relativeStateSum
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun ⟨Γ, hΓ, hr⟩ => ?_
  have hne : ∀ s : OrdSimplex K, s.support ∉ (⊥ : PreAbstractSimplicialComplex V).faces :=
    fun _ h => h
  let E : (∀ κ : K.OrdTetrahedron, Fin (Module.finrank k (Γ.AssocSpace true κ))) ≃
        ∀ κ : {κ : K.OrdTetrahedron //
          (OrdSimplex.tetrahedron κ).support ∉ (⊥ : PreAbstractSimplicialComplex V).faces},
          Fin (Module.finrank k (Γ.AssocSpace true κ.1)) :=
    ⟨fun c κ => c κ.1, fun c κ => c ⟨κ, hne _⟩, fun _ => rfl, fun _ => rfl⟩
  have hglue : ∀ {s : Bool} (x : ∀ κ, (restrict Γ bot_le).AssocSpace s κ)
      (v : ∀ κ : {κ : K.OrdTetrahedron //
        (OrdSimplex.tetrahedron κ).support ∉ (⊥ : PreAbstractSimplicialComplex V).faces},
        Γ.AssocSpace s κ.1), glue bot_le x v = fun κ => v ⟨κ, hne _⟩ :=
    fun x v => funext fun κ => dif_neg (hne _)
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun c => ?_
  rw [← finprod_comp_equiv (Equiv.subtypeUnivEquiv hne).symm]
  simp only [hglue]
  rfl

end Closed

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- On a closed oriented triangulation, with the labels in a simplicial skeleton, the state sum with
boundary is the state sum. -/
theorem relativeStateSum_eq_stateSum [CharZero k] (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (ω : Skeleton M)
    (oT : T.Orientation 4)
    (oK : T.complex.toPreAbstractSimplicialComplex.realization.Orientation 4)
    (ho : ∀ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      oK.toFun (fun i => Finsupp.single (ξ.toFun i) 1) = 1 ↔
        ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (hK : IsBoundaryPair _ ⊥) (Γ₀ : State M ⊥) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ) :
    relativeStateSum h S (RepresentativesSanity.ofSkeleton ω) oK hK Γ₀ x y =
      stateSum h S hS hT ω oT := by
  rw [relativeStateSum_bot]
  unfold stateSum stateSumWith
  refine finsum_congr fun Γ => ?_
  have := Finite.of_injective (OrdSimplex.tetrahedron
    (K := T.complex.toPreAbstractSimplicialComplex)) fun _ _ => by simp
  have hc : Nat.card T.complex.toPreAbstractSimplicialComplex.vertices = T.numVertices :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv
      (p := (· ∈ T.complex.toPreAbstractSimplicialComplex.vertices))
      fun v => T.singleton_mem v)).trans (by simp)
  rw [State.action_eq_finsum_ite, mul_finsum]
  refine finsum_congr fun c => ?_
  refine (WeightSanity.finprod_weight h S oK Γ.1 _ _).trans ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (by rw [hc]) rfl) rfl)
    (finprod_congr fun ξ => ?_)
  exact if_congr (ho ξ) (congrArg₂ _ rfl rfl) (congrArg₂ _ rfl rfl)

end Published2.DouglasReutter.RelativeStateSumSanity
