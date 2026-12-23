import Canon.RepresentationTheory.RepresentationRing
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Trace

open CategoryTheory MonoidalCategory

namespace FDRep

section Character

variable {G : Type} [Monoid G]

/-- The character at `g`, `V ↦ tr ρ_V(g)`, on isomorphism classes. It is multiplicative
because the trace of a tensor product is the product of the traces. -/
noncomputable def charSkel (g : G) : Skeleton (FDRep ℝ G) →* ℝ where
  toFun := Quotient.lift (fun V : FDRep ℝ G => LinearMap.trace ℝ V (V.ρ g)) fun V W ⟨e⟩ => by
    rw [FDRep.Iso.conj_ρ e g, LinearMap.trace_conj']
  map_one' := by
    change LinearMap.trace ℝ ℝ LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    obtain ⟨V, rfl⟩ : ∃ V : FDRep ℝ G, toSkeleton V = X := ⟨X.out, Quotient.out_eq X⟩
    obtain ⟨W, rfl⟩ : ∃ W : FDRep ℝ G, toSkeleton W = Y := ⟨Y.out, Quotient.out_eq Y⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    exact LinearMap.trace_tensorProduct' (V.ρ g) (W.ρ g)

/-- The character at `g` as a ring homomorphism on the Grothendieck ring. It is well
defined because the trace is additive on biproducts. -/
noncomputable def charHom (g : G) : GrothendieckRing G →+* ℝ :=
  Ideal.Quotient.lift _ (FreeAbelianGroup.liftMonoid (charSkel g)) fun x hx => by
    refine (Ideal.span_le (I := RingHom.ker (FreeAbelianGroup.liftMonoid (charSkel g)))).2 ?_ hx
    rintro _ ⟨V₁, V₂, b, ⟨hb⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
    change LinearMap.trace ℝ b.pt (b.pt.ρ g) - LinearMap.trace ℝ V₁ (V₁.ρ g) -
      LinearMap.trace ℝ V₂ (V₂.ρ g) = 0
    have hT : b.inl.hom.hom.hom ∘ₗ b.fst.hom.hom.hom + b.inr.hom.hom.hom ∘ₗ b.snd.hom.hom.hom =
        LinearMap.id :=
        congrArg (fun f : b.pt ⟶ b.pt => f.hom.hom.hom) (Limits.IsBilimit.binary_total hb)
    have h1 : b.fst.hom.hom.hom ∘ₗ b.inl.hom.hom.hom = LinearMap.id :=
      congrArg (fun f : V₁ ⟶ V₁ => f.hom.hom.hom) b.inl_fst
    have h2 : b.snd.hom.hom.hom ∘ₗ b.inr.hom.hom.hom = LinearMap.id :=
      congrArg (fun f : V₂ ⟶ V₂ => f.hom.hom.hom) b.inr_snd
    have c1 : b.fst.hom.hom.hom ∘ₗ b.pt.ρ g = V₁.ρ g ∘ₗ b.fst.hom.hom.hom :=
      congrArg (fun f : b.pt.V ⟶ V₁.V => f.hom.hom) (b.fst.comm g)
    have c2 : b.snd.hom.hom.hom ∘ₗ b.pt.ρ g = V₂.ρ g ∘ₗ b.snd.hom.hom.hom :=
      congrArg (fun f : b.pt.V ⟶ V₂.V => f.hom.hom) (b.snd.comm g)
    have k1 : LinearMap.trace ℝ b.pt ((b.pt.ρ g ∘ₗ b.inl.hom.hom.hom) ∘ₗ b.fst.hom.hom.hom) =
        LinearMap.trace ℝ V₁ (V₁.ρ g) := by
      rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, c1, LinearMap.comp_assoc, h1,
        LinearMap.comp_id]
    have k2 : LinearMap.trace ℝ b.pt ((b.pt.ρ g ∘ₗ b.inr.hom.hom.hom) ∘ₗ b.snd.hom.hom.hom) =
        LinearMap.trace ℝ V₂ (V₂.ρ g) := by
      rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, c2, LinearMap.comp_assoc, h2,
        LinearMap.comp_id]
    have hρ : b.pt.ρ g = (b.pt.ρ g ∘ₗ b.inl.hom.hom.hom) ∘ₗ b.fst.hom.hom.hom +
        (b.pt.ρ g ∘ₗ b.inr.hom.hom.hom) ∘ₗ b.snd.hom.hom.hom := by
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, hT, LinearMap.comp_id]
    rw [hρ, map_add, k1, k2]
    ring

/-- The class `[V]` is the class of `V`: the character at `g` sends it to `tr ρ_V(g)`. -/
theorem charHom_of (g : G) (V : FDRep ℝ G) :
    charHom g (GrothendieckRing.of V) = LinearMap.trace ℝ V (V.ρ g) := by
  erw [Ideal.Quotient.lift_mk, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
  all_goals rfl

/-- The relation of the Grothendieck ring: `[V₁ ⊞ V₂] = [V₁] + [V₂]` for every biproduct. -/
theorem GrothendieckRing.of_bicone_pt {V₁ V₂ : FDRep ℝ G} (b : Limits.BinaryBicone V₁ V₂)
    (hb : b.IsBilimit) :
    GrothendieckRing.of b.pt = GrothendieckRing.of V₁ + GrothendieckRing.of V₂ := by
  have h : Ideal.Quotient.mk _ (FreeAbelianGroup.of (toSkeleton b.pt) -
      FreeAbelianGroup.of (toSkeleton V₁) - FreeAbelianGroup.of (toSkeleton V₂)) =
      (0 : GrothendieckRing G) :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨V₁, V₂, b, ⟨hb⟩, rfl⟩)
  rw [map_sub, map_sub] at h
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h)

end Character

/-- Positive case: for a discrete monoid every representation is continuous, so RO(G) is the
whole Grothendieck ring. -/
theorem realRepresentationRing_eq_top {G : Type} [Monoid G] [TopologicalSpace G]
    [DiscreteTopology G] : realRepresentationRing G = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of X =>
    obtain ⟨V, rfl⟩ : ∃ V : FDRep ℝ G, toSkeleton V = X := ⟨X.out, Quotient.out_eq X⟩
    exact Subring.subset_closure ⟨V, fun _ _ => continuous_of_discreteTopology, rfl⟩
  | neg X h => rw [map_neg]; exact neg_mem (h (Subring.mem_top _))
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha (Subring.mem_top _)) (hb (Subring.mem_top _))

/-- The group {±1} = ℤˣ with the indiscrete topology. -/
def SignInd : Type := ℤˣ

instance : CommGroup SignInd := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace SignInd := ⊤

/-- The sign representation of {±1} on ℝ, `u ↦ (u : ℝ)`. -/
noncomputable def signIndRep : Representation ℝ SignInd ℝ :=
  (Algebra.lsmul ℝ ℝ ℝ).toRingHom.toMonoidHom.comp
    ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ))

/-- Non-instance: the sign representation of {±1} with the indiscrete topology is not
continuous (its matrix coefficient takes the values 1 and -1 on an indiscrete space). -/
theorem not_isContinuous_signIndRep : ¬ (FDRep.of signIndRep).IsContinuous := by
  intro h
  have hc : Continuous fun u : SignInd => signIndRep u (1 : ℝ) := h (1 : ℝ) LinearMap.id
  have ho := (TopologicalSpace.isOpen_top_iff _).1 (isOpen_lt (continuous_const (y := (0 : ℝ))) hc)
  have h1 : signIndRep (1 : ℤˣ) (1 : ℝ) = 1 := by
    change (((1 : ℤˣ) : ℤ) : ℝ) • (1 : ℝ) = 1
    norm_num
  have h2 : signIndRep (-1 : ℤˣ) (1 : ℝ) = -1 := by
    change (((-1 : ℤˣ) : ℤ) : ℝ) • (1 : ℝ) = -1
    norm_num
  rcases ho with ho | ho
  · have h' : (1 : ℤˣ) ∈ {u : SignInd | (0 : ℝ) < signIndRep u 1} := by
      show (0 : ℝ) < signIndRep (1 : ℤˣ) 1
      rw [h1]
      exact one_pos
    rw [ho] at h'
    exact h'
  · have h' : (0 : ℝ) < signIndRep (-1 : ℤˣ) 1 :=
      (ho ▸ Set.mem_univ _ : (-1 : ℤˣ) ∈ {u : SignInd | (0 : ℝ) < signIndRep u 1})
    rw [h2] at h'
    norm_num at h'

/-- Negative case: for {±1} with the indiscrete topology, the class of the sign representation
does not lie in RO(G). A continuous representation of an indiscrete group has constant matrix
coefficients, so every element of RO(G) has the same character at `1` and at `-1`; the sign
class has character `1` at `1` and `-1` at `-1`. So RO(G) is not the whole Grothendieck ring.
Catalogue: ht-def-representation-ring-5. -/
theorem signIndRep_class_not_mem_realRepresentationRing :
    GrothendieckRing.of (FDRep.of signIndRep) ∉ realRepresentationRing SignInd := by
  intro hmem
  obtain ⟨m, hmdef⟩ : ∃ m : SignInd, m = (-1 : ℤˣ) := ⟨_, rfl⟩
  have key : realRepresentationRing SignInd ≤
      (charHom (G := SignInd) 1).eqLocus (charHom m) := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨V, hV, rfl⟩
    refine (charHom_of 1 V).trans (Eq.trans ?_ (charHom_of m V).symm)
    have hρ : V.ρ 1 = V.ρ m := by
      refine LinearMap.ext fun v => sub_eq_zero.1 ?_
      refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
      rw [map_sub, sub_eq_zero]
      have ho := (TopologicalSpace.isOpen_top_iff _).1
        ((isOpen_compl_singleton (x := f (V.ρ 1 v))).preimage (hV v f))
      by_contra hne
      rcases ho with ho | ho
      · have hm : m ∈ (fun g : SignInd => f (V.ρ g v)) ⁻¹' {f (V.ρ 1 v)}ᶜ :=
          fun h => hne (Set.mem_singleton_iff.1 h).symm
        rw [ho] at hm
        exact hm
      · have hm : (1 : SignInd) ∈ (fun g : SignInd => f (V.ρ g v)) ⁻¹' {f (V.ρ 1 v)}ᶜ :=
          ho ▸ Set.mem_univ _
        exact hm rfl
    rw [hρ]
  have h0 : charHom (G := SignInd) 1 (GrothendieckRing.of (FDRep.of signIndRep)) =
      charHom m (GrothendieckRing.of (FDRep.of signIndRep)) := key hmem
  have h := (charHom_of 1 _).symm.trans (h0.trans (charHom_of m _))
  have e1 : (FDRep.of signIndRep).ρ (1 : SignInd) = 1 := map_one _
  have e2 : (FDRep.of signIndRep).ρ m = -1 := by
    subst hmdef
    refine LinearMap.ext fun x => ?_
    change (((-1 : ℤˣ) : ℤ) : ℝ) • x = -x
    norm_num
  rw [e1, e2, map_neg, LinearMap.trace_one, Module.finrank_self] at h
  norm_num at h

/-- Positive case: for the discrete group {±1} = ℤˣ, the sign representation `u ↦ (u : ℝ)` on ℝ
has continuous orbit maps, and its class in RO(ℤˣ) has character `-1` at `-1`. So the class
records the action, not only the dimension (the trivial action on ℝ has character `1`; not proved here).
Catalogue: ht-def-representation-ring-5. -/
theorem charHom_ofRep_sign :
    (∀ w : ℝ, Continuous fun u : ℤˣ => (Algebra.lsmul ℝ ℝ ℝ).toRingHom.toMonoidHom.comp
      ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)) u w) ∧
    ∀ hρ, charHom (-1 : ℤˣ) (realRepresentationRing.ofRep
      ((Algebra.lsmul ℝ ℝ ℝ).toRingHom.toMonoidHom.comp
        ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ))) hρ : GrothendieckRing ℤˣ) =
      -1 := by
  refine ⟨fun _ => continuous_of_discreteTopology, fun hρ => ?_⟩
  change charHom _ (GrothendieckRing.of _) = _
  rw [charHom_of]
  have e : (FDRep.of ((Algebra.lsmul ℝ ℝ ℝ).toRingHom.toMonoidHom.comp
      ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)))).ρ (-1 : ℤˣ) = -1 := by
    refine LinearMap.ext fun x => ?_
    change (((-1 : ℤˣ) : ℤ) : ℝ) • x = -x
    norm_num
  rw [e, map_neg, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]

end FDRep
