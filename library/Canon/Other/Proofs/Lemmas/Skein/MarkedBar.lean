import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Window
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra

/-!
# The bar involution of the Muller algebra

Reversing all crossing data sends a Kauffman triple to one with the two smoothings exchanged and a
superposition to the superposition in the other order. So it gives an isomorphism from the Muller
algebra at `v` to the opposite of the one at `v⁻¹`, Muller's bar involution.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A positive frame stays positive when it is turned by a quarter. -/
lemma IsPositiveFrame.quarter {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame x v w) : IsPositiveFrame x w (-v) := by
  obtain ⟨f, hf, ho, hpos⟩ := h
  refine ⟨f, hf, ho, lt_of_lt_of_eq hpos ?_⟩
  set c := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have h₁ : (fun i => ![w, -v] (Fin.cast c i)) =
      Function.update (fun i => ![w, v] (Fin.cast c i)) (Fin.cast c.symm 1) ((-1 : ℝ) • v) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  have h₂ : Function.update (fun i => ![w, v] (Fin.cast c i)) (Fin.cast c.symm 1) v =
      (fun i => ![v, w] (Fin.cast c i)) ∘ Equiv.swap (Fin.cast c.symm 0) (Fin.cast c.symm 1) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  rw [h₁, f.map_update_smul, h₂, f.map_swap _ (by simp [Fin.ext_iff])]
  simp

open discSurface (quarterTurn quarterTurn_apply)

lemma IsPlanarWindow.comp_quarterTurn {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (h : IsPlanarWindow S φ) : IsPlanarWindow S (φ ∘ quarterTurn) ∧
      ∀ z, mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ quarterTurn) z (EuclideanSpace.single 0 1) =
          mfderiv (𝓡 2) (𝓡∂ 2) φ (quarterTurn z) (EuclideanSpace.single 1 1) ∧
        mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ quarterTurn) z (EuclideanSpace.single 1 1) =
          -mfderiv (𝓡 2) (𝓡∂ 2) φ (quarterTurn z) (EuclideanSpace.single 0 1) := by
  have hd : ∀ z e, mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ quarterTurn) z e =
      mfderiv (𝓡 2) (𝓡∂ 2) φ (quarterTurn z) (quarterTurn e) := fun z e => by
    rw [mfderiv_comp z ((h.1 (quarterTurn z)).mdifferentiableAt (by simp))
      quarterTurn.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, quarterTurn.fderiv]
    rfl
  have he : ∀ z, mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ quarterTurn) z (EuclideanSpace.single 0 1) =
        mfderiv (𝓡 2) (𝓡∂ 2) φ (quarterTurn z) (EuclideanSpace.single 1 1) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ quarterTurn) z (EuclideanSpace.single 1 1) =
        -mfderiv (𝓡 2) (𝓡∂ 2) φ (quarterTurn z) (EuclideanSpace.single 0 1) := fun z => by
    have e1 : quarterTurn (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 :=
      plane_ext (by simp [quarterTurn_apply]) (by simp [quarterTurn_apply])
    have e2 : quarterTurn (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 0 1) :=
      plane_ext (by simp [quarterTurn_apply]) (by simp [quarterTurn_apply])
    exact ⟨(hd z _).trans (congrArg _ e1),
      (hd z _).trans ((congrArg _ e2).trans (map_neg _ _))⟩
  have hinj : Function.Injective quarterTurn := fun a b e => by
    rw [quarterTurn_apply, quarterTurn_apply] at e
    exact plane_ext (by simpa using congrArg (fun v => v 1) e)
      (by simpa using congrArg (fun v => v 0) e)
  refine ⟨⟨h.1.comp quarterTurn.contDiff.contMDiff, h.2.1.comp hinj, fun z => ?_⟩, he⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 (quarterTurn z)
  refine ⟨h1, h2, ?_⟩
  rw [(he z).1, (he z).2]
  exact h3.quarter

/-- In the window turned by a quarter the two smoothings change places. -/
lemma CurveDiagram.IsResolution.comp_quarterTurn {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    {D DA DB : CurveDiagram S} (h : CurveDiagram.IsResolution φ D DA DB) :
    CurveDiagram.IsResolution (φ ∘ quarterTurn) D DB DA := by
  obtain ⟨hw, h0, hA, hB, hA', hB'⟩ := h
  have himg : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))}, (∀ v, quarterTurn v ∈ B ↔ v ∈ A) →
      (φ ∘ quarterTurn) '' A = φ '' B := fun {A B} hAB => by
    rw [image_comp]
    refine congrArg _ (Set.ext fun w => ⟨?_, fun hw' => ?_⟩)
    · rintro ⟨v, hv, rfl⟩; exact (hAB v).2 hv
    · have e : quarterTurn (planePoint (w 1) (-w 0)) = w := by
        rw [quarterTurn_apply]; exact plane_ext (by simp) (by simp)
      exact ⟨_, (hAB _).1 (e.symm ▸ hw'), e⟩
  have hsq : ∀ v, quarterTurn v ∈ modelSquare ↔ v ∈ modelSquare := fun v => by
    simp [modelSquare, quarterTurn_apply, Fin.forall_fin_two, and_comm]
  have eS := himg hsq
  have e0 := himg (A := crossingShape ∩ modelSquare) (B := crossingShape ∩ modelSquare)
    fun v => and_congr (by simp [crossingShape, quarterTurn_apply, or_comm]) (hsq v)
  have eA := himg (A := smoothingShapeA ∩ modelSquare) (B := smoothingShapeB ∩ modelSquare)
    fun v => and_congr (by
      show quarterTurn v 0 * quarterTurn v 1 = _ ↔ v 0 * v 1 = _
      simp only [quarterTurn_apply, planePoint_zero, planePoint_one]
      rw [show (-v 1 - v 0) ^ 2 = (v 0 + v 1) ^ 2 by ring]
      constructor <;> intro e <;> linarith) (hsq v)
  have eB := himg (A := smoothingShapeB ∩ modelSquare) (B := smoothingShapeA ∩ modelSquare)
    fun v => and_congr (by
      show quarterTurn v 0 * quarterTurn v 1 = _ ↔ v 0 * v 1 = _
      simp only [quarterTurn_apply, planePoint_zero, planePoint_one]
      rw [show (-v 1 + v 0) ^ 2 = (v 0 - v 1) ^ 2 by ring]
      constructor <;> intro e <;> linarith) (hsq v)
  refine ⟨hw.comp_quarterTurn.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eS, e0, h0]
  · rw [eS, eA, hB]
  · rw [eS, eB, hA]
  · rw [eS, hB']
  · rw [eS, hA']

namespace Link

variable {L L' : Link S}

/-- The link with all crossing data reversed. -/
def reverse (L : Link S) : Link S where
  toCurveDiagram := L.toCurveDiagram
  height i t := -L.height i t
  continuous_height i := (L.continuous_height i).neg
  periodic_height i hi t := congrArg Neg.neg (L.periodic_height i hi t)
  height_ne i j s hs t ht he hne h := L.height_ne i j s hs t ht he hne (neg_injective h)

lemma reverse_reverse (L : Link S) : L.reverse.reverse = L := by
  obtain ⟨D, h, h₁, h₂, h₃⟩ := L
  simp [reverse]

lemma reverse_isOver {x : S.carrier} {u w : EuclideanSpace ℝ (Fin 2)} :
    L.reverse.IsOver x u w ↔ L.IsOver x w u := by
  constructor <;> rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
  · exact ⟨j, t, ht, i, s, hs, hj, hi, neg_lt_neg_iff.1 hlt, hw, hu⟩
  · exact ⟨j, t, ht, i, s, hs, hj, hi, neg_lt_neg_iff.2 hlt, hw, hu⟩

lemma reverse_isOver_eq (h : L.IsOver = L'.IsOver) : L.reverse.IsOver = L'.reverse.IsOver := by
  funext x u w
  exact propext (reverse_isOver.trans ((iff_of_eq (by rw [h])).trans reverse_isOver.symm))

/-- Away from the marked points a direction of the lower strand may be turned round. -/
lemma IsOver.neg_right {x : S.carrier} (hx : x ∉ S.marked) {u w : EuclideanSpace ℝ (Fin 2)}
    (h : L.IsOver x u w) : L.IsOver x u (-w) := by
  obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, r, hr, -, hw⟩ := h
  refine ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, -r, neg_ne_zero.2 hr, fun ha => ?_,
    by rw [hw, neg_smul]⟩
  have ht' := (mem_innerDomain_or_eq_endParam ht).resolve_right fun ⟨hja, b, hb⟩ =>
    hx (hj ▸ hb ▸ L.isTransverse.end_mem_marked hja b)
  rw [ha] at ht'
  exact ⟨fun e => absurd ht'.1 (by simp [e]), fun e => absurd ht'.2 (by simp [e])⟩

lemma IsHomotopic.reverse (h : L.IsHomotopic L') : L.reverse.IsHomotopic L'.reverse := by
  induction h with
  | rel L L' hs =>
    obtain ⟨Φ, e, hA, hc, hh, hcmp, h0, h0', h1, ho⟩ := hs
    exact .rel _ _ ⟨fun s => (Φ s).reverse, e, hA, hc, fun i => (hh i).neg,
      fun s a ha b hb hp => (neg_lt_neg_iff.trans ((hcmp s b hb a ha hp.symm).trans
        neg_lt_neg_iff.symm)), h0, fun i t ht => congrArg Neg.neg (h0' i ht), h1,
      reverse_isOver_eq ho⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma IsSuperposition.reverse {X Y : Link S} (h : IsSuperposition X Y L) :
    IsSuperposition Y.reverse X.reverse L.reverse := by
  refine ⟨⟨h.1.1.trans (union_comm _ _), fun x => (h.1.2 x).symm⟩, fun x u w => ?_⟩
  rw [reverse_isOver, reverse_isOver, reverse_isOver, h.2 x w u, or_left_comm, and_comm]
  rfl

lemma reverse_endpointTwist (L : Link S) : L.reverse.endpointTwist = -L.endpointTwist := by
  classical
  unfold endpointTwist
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h₁ h₂
  · show ((SignType.sign (-_ - -_) : SignType) : ℤ) = _
    rw [← neg_sub', Left.sign_neg, SignType.coe_neg]
  · exact absurd h₁ h₂
  · exact absurd ‹_› h₁
  · simp

lemma SameCrossings.reverse (h : L.SameCrossings L') : L.reverse.SameCrossings L'.reverse :=
  ⟨h.1, fun x hx => funext₂ fun u w => propext (reverse_isOver.trans
    ((iff_of_eq (by rw [h.2 x hx])).trans reverse_isOver.symm))⟩

lemma IsKauffmanTriple.reverse {LA LB : Link S} (h : L.IsKauffmanTriple LA LB) :
    L.reverse.IsKauffmanTriple LB.reverse LA.reverse := by
  obtain ⟨φ, hres, ho, hall⟩ := h
  have hw := hres.1.comp_quarterTurn
  refine ⟨φ ∘ quarterTurn, hres.comp_quarterTurn, ?_, fun x hx => ?_⟩
  · rw [(hw.2 0).1, (hw.2 0).2, Function.comp_apply, map_zero]
    exact (reverse_isOver.2 ho).neg_right (hres.1.2.2 0).2.1
  · have hx' : x ∉ φ '' modelSquare := by
      rintro ⟨v, hv, rfl⟩
      refine hx ⟨planePoint (v 1) (-v 0), ?_, ?_⟩
      · intro i
        fin_cases i
        · simpa using hv 1
        · simpa using hv 0
      · rw [Function.comp_apply, quarterTurn_apply]
        exact congrArg φ (plane_ext (by simp) (by simp))
    constructor <;> funext u w <;> refine propext (reverse_isOver.trans (Iff.trans ?_
      reverse_isOver.symm))
    · rw [(hall x hx').2]
    · rw [(hall x hx').1]

end Link

namespace MullerAlgebra

open MulOpposite

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Reversing the crossing data gives a map to the opposite algebra at `v⁻¹`. -/
lemma exists_barHom (S : MarkedSurface) :
    ∃ φ : MullerAlgebra S R v →ₐ[R] (MullerAlgebra S R v⁻¹)ᵐᵒᵖ,
      ∀ L, φ (mk R v L) = op (mk R v⁻¹ L.reverse) := by
  let g : FreeAlgebra R (Link S) →ₐ[R] (MullerAlgebra S R v⁻¹)ᵐᵒᵖ :=
    FreeAlgebra.lift R fun L => op (mk R v⁻¹ L.reverse)
  have hmk : ∀ {a b : FreeAlgebra R (Link S)}, mullerRelation S R v⁻¹ a b →
      RingQuot.mkAlgHom R (mullerRelation S R v⁻¹) a = RingQuot.mkAlgHom R _ b :=
    fun h => RingQuot.mkAlgHom_rel R h
  have hz : ∀ n : ℤ, v ^ n = v⁻¹ ^ (-n) := fun n => by rw [inv_zpow', neg_neg]
  have hr : ∀ a b, mullerRelation S R v a b → g a = g b := by
    rintro a b (⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, h, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
      ⟨L, h, rfl, rfl⟩) <;>
      simp only [g, map_mul, map_smul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply,
        ← op_mul, ← op_smul, ← op_add, ← op_one, ← op_zero] <;> refine congrArg op ?_
    · exact hmk (.inl ⟨_, _, h.reverse, rfl, rfl⟩)
    · have he : (Link.empty S).reverse = Link.empty S := by
        simp only [Link.reverse, Link.empty, Link.mk.injEq, heq_eq_eq, true_and]
        exact funext fun i => i.elim0
      rw [he]
      simpa [mk] using hmk (.inr (.inl ⟨rfl, rfl⟩))
    · simpa [mk] using hmk (.inr (.inr (.inl ⟨_, _, _, h.reverse, rfl, rfl⟩)))
    · refine (hmk (.inr (.inr (.inr (.inl ⟨_, _, h.reverse, rfl, rfl⟩))))).trans ?_
      rw [map_smul, Link.reverse_endpointTwist, Link.reverse_endpointTwist, hz, neg_sub, neg_sub_neg]
      rfl
    · refine (hmk (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.reverse, rfl, rfl⟩)))))).trans ?_
      rw [map_add, map_smul, map_smul, hz 2, hz (-2), neg_neg, add_comm]
      rfl
    · refine (hmk (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨L.reverse, L'.reverse, ⟨h.1, Link.reverse_isOver_eq h.2⟩, rfl, rfl⟩))))))).trans ?_
      rw [map_smul, hz 4, hz (-4), neg_neg]
      congr 1
      ring
    · simpa [mk] using hmk (.inr (.inr (.inr (.inr (.inr (.inr ⟨L.reverse, h, rfl, rfl⟩))))))
  exact ⟨RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩, fun L =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- The bar involution: an isomorphism from the algebra at `v` to the opposite one at `v⁻¹` which
sends each link to the link with the same points and all crossing data reversed. -/
theorem exists_bar (S : MarkedSurface) :
    ∃ φ : MullerAlgebra S R v →ₐ[R] (MullerAlgebra S R v⁻¹)ᵐᵒᵖ, Function.Bijective φ ∧
      ∀ L, φ (mk R v L) = op (mk R v⁻¹ L.reverse) := by
  obtain ⟨φ, hφ⟩ := exists_barHom v S
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MullerAlgebra S R v⁻¹ →ₐ[R] (MullerAlgebra S R v)ᵐᵒᵖ,
      ∀ L, ψ (mk R v⁻¹ L) = op (mk R v L.reverse) := exists_barHom v⁻¹ S
  let ψ' : (MullerAlgebra S R v⁻¹)ᵐᵒᵖ →ₐ[R] MullerAlgebra S R v :=
    ((AlgEquiv.opOp R (MullerAlgebra S R v)).symm.toAlgHom).comp (AlgHom.op ψ)
  refine ⟨φ, Function.bijective_iff_has_inverse.2 ⟨ψ', ?_, ?_⟩, hφ⟩
  · intro x
    refine DFunLike.congr_fun (f := ψ'.comp φ) (g := AlgHom.id R _) ?_ x
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun L => ?_))
    show ψ' (φ (mk R v L)) = mk R v L
    rw [hφ]
    show unop (ψ (mk R v⁻¹ L.reverse)) = _
    rw [hψ, unop_op, Link.reverse_reverse]
  · intro y
    have key : φ.comp ψ' = AlgHom.id R _ := by
      refine (AlgHom.op (R := R) (A := MullerAlgebra S R v⁻¹)).symm.injective ?_
      refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun L => ?_))
      show unop (φ (unop (ψ (mk R v⁻¹ L)))) = mk R v⁻¹ L
      rw [hψ, unop_op]
      show unop (φ (mk R v L.reverse)) = _
      rw [hφ, unop_op, Link.reverse_reverse]
    exact DFunLike.congr_fun key y

end MullerAlgebra

end Canon.MarkedSurface
