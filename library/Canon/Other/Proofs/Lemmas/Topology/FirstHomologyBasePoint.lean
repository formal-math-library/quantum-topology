import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Changing the base point of first homology

The isomorphism of first homology groups given by a path does not depend on the path, since two
of them differ by an inner automorphism of the fundamental group.
-/

noncomputable section

namespace Canon

namespace AbelianizedFundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The change of base point along a path. -/
def conj {x y : X} (a : Path x y) :
    AbelianizedFundamentalGroup X x ≃+ AbelianizedFundamentalGroup X y :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath a).abelianizationCongr.toAdditive

/-- On the class of a loop the change of base point conjugates the loop. -/
@[simp]
lemma conj_homologyClass {x y : X} (a : Path x y) (g : FundamentalGroup X x) :
    conj a (abelianizedClass g) =
      abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g) :=
  rfl

/-- The change of base point does not depend on the path. -/
theorem conj_eq {x y : X} (a b : Path x y) : conj a = conj b := by
  refine AddEquiv.ext fun c => ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  set d : FundamentalGroup X y := FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk b).symm.trans (Path.Homotopic.Quotient.mk a))
  have key : FundamentalGroup.fundamentalGroupMulEquivOfPath a g =
      d * FundamentalGroup.fundamentalGroupMulEquivOfPath b g * d⁻¹ := by
    obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
      Quotient.inductionOn g fun p => ⟨p, rfl⟩
    show (Path.Homotopic.Quotient.mk a).symm.trans
        ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk a)) = _
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    show _ = (((Path.Homotopic.Quotient.mk b).symm.trans (Path.Homotopic.Quotient.mk a)).symm.trans
      (((Path.Homotopic.Quotient.mk b).symm.trans ((Path.Homotopic.Quotient.mk p).trans
        (Path.Homotopic.Quotient.mk b))).trans
          ((Path.Homotopic.Quotient.mk b).symm.trans (Path.Homotopic.Quotient.mk a))))
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 ?_
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    generalize Path.Homotopic.Quotient.mk a = A
    generalize Path.Homotopic.Quotient.mk b = B
    generalize Path.Homotopic.Quotient.mk p = P
    rw [quotient_trans_symm, quotient_symm_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  rw [conj_homologyClass, conj_homologyClass, key]
  refine congrArg Additive.ofMul ?_
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- A path back undoes the change of base point. -/
theorem conj_conj {x y : X} (a : Path x y) (b : Path y x) (c : AbelianizedFundamentalGroup X x) :
    conj b (conj a c) = c := by
  rw [conj_eq b a.symm]
  have h : conj a.symm = (conj a).symm := by
    refine AddEquiv.ext fun e => (conj a).injective ?_
    rw [AddEquiv.apply_symm_apply]
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul e)
    obtain rfl : abelianizedClass g = e := congrArg Additive.ofMul hg
    rw [conj_homologyClass, conj_homologyClass]
    refine congrArg abelianizedClass ?_
    obtain ⟨p, rfl⟩ : ∃ p : Path y y, FundamentalGroup.fromPath (.mk p) = g :=
      Quotient.inductionOn g fun p => ⟨p, rfl⟩
    show (Path.Homotopic.Quotient.mk a).symm.trans (((Path.Homotopic.Quotient.mk a.symm).symm.trans
      ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk a.symm))).trans
        (Path.Homotopic.Quotient.mk a)) = Path.Homotopic.Quotient.mk p
    simp only [Path.Homotopic.Quotient.mk_symm]
    generalize Path.Homotopic.Quotient.mk a = A
    generalize Path.Homotopic.Quotient.mk p = P
    simp only [Path.Homotopic.Quotient.trans_assoc]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  rw [h, AddEquiv.symm_apply_apply]

/-- The change of base point along a composite path is the composite of the changes. -/
theorem conj_trans {x y z : X} (a : Path x y) (b : Path y z) (c : AbelianizedFundamentalGroup X x) :
    conj (a.trans b) c = conj b (conj a c) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  rw [conj_homologyClass, conj_homologyClass, conj_homologyClass]
  refine congrArg abelianizedClass ?_
  show (Path.Homotopic.Quotient.mk (a.trans b)).symm.trans ((Path.Homotopic.Quotient.mk p).trans
      (Path.Homotopic.Quotient.mk (a.trans b))) =
    (Path.Homotopic.Quotient.mk b).symm.trans (((Path.Homotopic.Quotient.mk a).symm.trans
      ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk a))).trans
        (Path.Homotopic.Quotient.mk b))
  rw [Path.Homotopic.Quotient.mk_trans, quotient_trans_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Two loops that a path intertwines have classes corresponding under the change of base point
along it. -/
theorem conj_homologyClass_of_homotopic {x y : X} (a : Path x y) {p : Path x x} {q : Path y y}
    (h : (p.trans a).Homotopic (a.trans q)) :
    conj a (abelianizedClass (FundamentalGroup.fromPath (.mk p))) =
      abelianizedClass (FundamentalGroup.fromPath (.mk q)) := by
  rw [conj_homologyClass]
  refine congrArg abelianizedClass ?_
  show (Path.Homotopic.Quotient.mk a).symm.trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk a)) = _
  rw [← Path.Homotopic.Quotient.mk_trans p a, Path.Homotopic.Quotient.eq.2 h,
    Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]
  simp

/-- The change of base point commutes with maps. -/
theorem map_conj (f : C(X, Y)) {x x' : X} (a : Path x x') (c : AbelianizedFundamentalGroup X x) :
    AbelianizedFundamentalGroup.map f x' (conj a c) =
      conj (a.map f.continuous) (AbelianizedFundamentalGroup.map f x c) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  show abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((a.symm.trans (p.trans a)).map f.continuous))) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

end AbelianizedFundamentalGroup

end Canon
