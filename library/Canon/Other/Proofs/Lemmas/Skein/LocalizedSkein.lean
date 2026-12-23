import Canon.Other.Proofs.Skein.Marked.Localization

/-!
# The universal property of the localised skein algebra

The classes of boundary curves are units in the localised skein algebra, and a homomorphism of
the Muller algebra which makes them units extends to it in exactly one way.
-/

noncomputable section

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ} {A : Type*} [Ring A] [Algebra R A]

/-- The class of a boundary curve is a unit in the localised skein algebra. -/
theorem isUnit_toLocalized_boundaryCurve (L : Link S) (h : L.IsBoundaryCurve) :
    IsUnit (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) := by
  refine ⟨⟨_, LocalizedSkeinAlgebra.ofFree S R v (FreeAlgebra.ι R (.inr ⟨L, h⟩)), ?_, ?_⟩, rfl⟩
  · exact (map_mul _ _ _).symm.trans ((LocalizedSkeinAlgebra.ofFree_rel
      (.inr (.inr (.inr (.inl ⟨⟨L, h⟩, rfl, rfl⟩))))).trans (map_one _))
  · exact (map_mul _ _ _).symm.trans ((LocalizedSkeinAlgebra.ofFree_rel
      (.inr (.inr (.inr (.inr ⟨⟨L, h⟩, rfl, rfl⟩))))).trans (map_one _))

/-- A homomorphism which makes the classes of boundary curves units makes the bracelets made of
boundary arcs units. -/
theorem isUnit_map_boundaryBracelet (f : MullerAlgebra S R v →ₐ[R] A)
    (hf : ∀ L : Link S, L.IsBoundaryCurve → IsUnit (f (MullerAlgebra.mk R v L)))
    (ν : IntegerLamination S) (hν : ∀ i, ν.isArc i = true ∧ (ν.single i).IsBoundaryCurve) :
    IsUnit (f (ν.quantumBracelet R v)) := by
  rw [IntegerLamination.quantumBracelet, IntegerLamination.quantumProduct, map_smul,
    map_list_prod, Algebra.smul_def]
  refine ((Units.isUnit _).map _).mul (List.prod_induction IsUnit (fun _ _ => IsUnit.mul)
    isUnit_one fun d hd => ?_)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  simp only [(hν i).1, Bool.cond_true, map_pow, Polynomial.aeval_X]
  exact (hf _ (hν i).2).pow _

/-- A homomorphism which makes the classes of boundary curves units makes the bangles made of
boundary curves units. -/
theorem isUnit_map_boundaryBangle (f : MullerAlgebra S R v →ₐ[R] A)
    (hf : ∀ L : Link S, L.IsBoundaryCurve → IsUnit (f (MullerAlgebra.mk R v L)))
    (ν : IntegerLamination S) (hν : ∀ i, (ν.single i).IsBoundaryCurve) :
    IsUnit (f (ν.quantumBangle R v)) := by
  rw [IntegerLamination.quantumBangle, IntegerLamination.quantumProduct, map_smul,
    map_list_prod, Algebra.smul_def]
  refine ((Units.isUnit _).map _).mul (List.prod_induction IsUnit (fun _ _ => IsUnit.mul)
    isUnit_one fun d hd => ?_)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  cases ν.isArc i <;> simp only [Bool.cond_true, Bool.cond_false, map_pow, Polynomial.aeval_X] <;>
    exact (hf _ (hν i)).pow _

/-- Without loops the bangle of a lamination is its bracelet. -/
theorem IntegerLamination.quantumBangle_eq_quantumBracelet (ν : IntegerLamination S)
    (hν : ∀ i, ν.isArc i = true) : ν.quantumBangle R v = ν.quantumBracelet R v := by
  simp [IntegerLamination.quantumBangle, IntegerLamination.quantumBracelet,
    IntegerLamination.quantumProduct, hν]

/-- The extension to the localised skein algebra of a homomorphism which makes the classes of
boundary curves units. -/
def liftLocalized (f : MullerAlgebra S R v →ₐ[R] A)
    (hf : ∀ L : Link S, L.IsBoundaryCurve → IsUnit (f (MullerAlgebra.mk R v L))) :
    LocalizedSkeinAlgebra S R v →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim f fun L => ↑((hf L.1 L.2).unit⁻¹)), by
    rintro a b (⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨L, rfl, rfl⟩ |
      ⟨L, rfl, rfl⟩) <;> simp⟩

@[simp] theorem liftLocalized_toLocalized (f : MullerAlgebra S R v →ₐ[R] A)
    (hf : ∀ L : Link S, L.IsBoundaryCurve → IsUnit (f (MullerAlgebra.mk R v L)))
    (x : MullerAlgebra S R v) :
    liftLocalized f hf (MullerAlgebra.toLocalized R v x) = f x := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- A homomorphism of the localised skein algebra is determined by its values on the Muller
algebra. -/
theorem localized_algHom_ext {g g' : LocalizedSkeinAlgebra S R v →ₐ[R] A}
    (h : ∀ x, g (MullerAlgebra.toLocalized R v x) = g' (MullerAlgebra.toLocalized R v x)) :
    g = g' := by
  refine RingQuot.ringQuot_ext' R g g' (FreeAlgebra.hom_ext (funext fun z => ?_))
  rcases z with x | ⟨L, hL⟩
  · exact h x
  · have h1 := LocalizedSkeinAlgebra.ofFree_rel (S := S) (R := R) (v := v)
      (.inr (.inr (.inr (.inl ⟨⟨L, hL⟩, rfl, rfl⟩))))
    have h2 := LocalizedSkeinAlgebra.ofFree_rel (S := S) (R := R) (v := v)
      (.inr (.inr (.inr (.inr ⟨⟨L, hL⟩, rfl, rfl⟩))))
    rw [map_mul, map_one] at h1 h2
    refine left_inv_eq_right_inv (a := g (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)))
      ?_ ?_
    · exact (map_mul g _ _).symm.trans ((congrArg g h2).trans (map_one g))
    · rw [h]
      exact (map_mul g' _ _).symm.trans ((congrArg g' h1).trans (map_one g'))

end Canon.MarkedSurface
