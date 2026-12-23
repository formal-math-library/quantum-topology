import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# The operators of a coloured surface on a part of a state space

A punctured surface embedded in a closed surface that bounds standard handlebodies acts on their
state space. On an invariant subspace on which a loop round each puncture acts by the eigenvalue of
its colour this is an action of the operator algebra of the coloured surface. An operator of the
state space that carries the action of each skein to that of its image under a diffeomorphism
carries this action to its transform by the quantum representation, so when that transform has
finite order a power of the operator commutes with all operators of the coloured surface.

## Main definitions

* `Canon.QuantumRep.sideRepresentation`: the action of the skeins of the punctured surface;
* `Canon.QuantumRep.colouredSideAction`: the action of the coloured operator algebra;
* `Canon.QuantumRep.Intertwines`: an operator follows a diffeomorphism on the subspace.

## Main results

* `Canon.QuantumRep.Intertwines.colouredSideAction_mul`: the transform is the conjugation;
* `Canon.QuantumRep.Intertwines.commute_pow`: a fixed operator commutes with the power.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

/-- Conjugation by `u` that follows a bijection of finite order makes the power of `u` commute with
the values. -/
private theorem mul_pow_eq_of_conj {X Y : Type*} [Monoid X] [Monoid Y] (θ : X →* Y) {u : Y}
    {F : Type*} [Monoid F] [MulAction F X] {ρ : F} (h : ∀ x, θ (ρ • x) * u = u * θ x) {N : ℕ}
    (hN : ρ ^ N = 1) (x : X) : θ x * u ^ N = u ^ N * θ x := by
  have key : ∀ k, θ (ρ ^ k • x) * u ^ k = u ^ k * θ x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' ρ, pow_succ' u, mul_smul, ← mul_assoc, h, mul_assoc, ih, mul_assoc]
  simpa [hN] using key N

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Finset M}
  {G : ClosedOrientedManifold 2} {genera : List ℕ}
  {d : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
  {e : puncturedOpens P → G.carrier}
  (R : Type*) [CommRing R] (A : Rˣ)
  (hd : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
    (standardHandlebodyOrientation genera) d)
  (he : ContMDiff I (𝓡 2) ∞ e) (hei : Function.Injective e)
  (heo : IsOrientationPreserving (o.restrict (puncturedOpens P)) G.orientation e)

/-- The action of the skeins of the punctured surface through its embedding in the closed
surface. -/
def sideRepresentation : SkeinAlgebra (o.restrict (puncturedOpens P)) R A →ₐ[R]
    Module.End R (bhmvStateSpace R A genera) :=
  (bhmvRepresentation R A hd).comp (SkeinAlgebra.inducedMap R A he hei heo)

variable {R A}

/-- Null skeins act by zero. -/
theorem sideRepresentation_of_mem {x : SkeinAlgebra (o.restrict (puncturedOpens P)) R A}
    (hx : x ∈ nullSkeinIdeal (o.restrict (puncturedOpens P)) R A) :
    sideRepresentation R A hd he hei heo x = 0 :=
  (mem_nullSkeinIdeal _ R A).1 hx G genera d hd e he hei heo

variable {hd he hei heo} {c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4))}
  {W : Submodule R (bhmvStateSpace R A genera)}
  (hW : ∀ y, ∀ v ∈ W, sideRepresentation R A hd he hei heo y v ∈ W)
  (hc : ∀ (p : ↥(P : Set M)) (γ : SimpleClosedCurve I (puncturedOpens P)),
    γ.IsPeripheralAt (p : M) → ∀ v ∈ W,
      sideRepresentation R A hd he hei heo (SkeinAlgebra.mk _ R A γ.flatLift) v =
        meridianEigenvalue A (c p) • v)

/-- The skeins of the punctured surface on the invariant subspace. -/
def sideRestriction : SkeinAlgebra (o.restrict (puncturedOpens P)) R A →ₐ[R] Module.End R W :=
  AlgHom.ofLinearMap
    { toFun := fun y => (sideRepresentation R A hd he hei heo y).restrict (hW y)
      map_add' := fun y z => LinearMap.ext fun v => Subtype.ext (by simp)
      map_smul' := fun r y => LinearMap.ext fun v => Subtype.ext (by simp) }
    (LinearMap.ext fun v => Subtype.ext (by simp))
    fun y z => LinearMap.ext fun v => Subtype.ext (by simp)

/-- The operators of the punctured surface on the invariant subspace. -/
def operatorSideAction :
    OperatorAlgebra (o.restrict (puncturedOpens P)) R A →ₐ[R] Module.End R W :=
  Ideal.Quotient.liftₐ _ (sideRestriction hW) fun y hy => LinearMap.ext fun v => Subtype.ext (by
    show sideRepresentation R A hd he hei heo y v = 0
    rw [sideRepresentation_of_mem hd he hei heo hy, LinearMap.zero_apply])

/-- The value on the operator of a skein. -/
theorem coe_operatorSideAction (y : SkeinAlgebra (o.restrict (puncturedOpens P)) R A) (v : W) :
    (operatorSideAction hW (Ideal.Quotient.mk _ y) v : bhmvStateSpace R A genera) =
      sideRepresentation R A hd he hei heo y v :=
  rfl

/-- The operators of the coloured surface on the invariant subspace on which the loops round the
points have the eigenvalues of their colours. -/
def colouredSideAction : ColouredOperatorAlgebra o R A c →ₐ[R] Module.End R W :=
  Ideal.Quotient.liftₐ _ (operatorSideAction hW) fun _ hx =>
    (TwoSidedIdeal.mem_ker _).1 (mem_of_mem_meridianIdeal
      (J := TwoSidedIdeal.ker (operatorSideAction hW)) (fun p γ hγ =>
        (TwoSidedIdeal.mem_ker _).2 (LinearMap.ext fun v => Subtype.ext (by
          rw [map_sub, AlgHom.commutes]
          simp [coe_operatorSideAction, hc p γ hγ v v.2]))) hx)

variable (hd he hei heo W)

/-- An operator that keeps the subspace carries there the action of every skein to that of its
image under a diffeomorphism of the marked surface. -/
structure Intertwines (f : markedDiffeomorphismGroup o (P : Set M))
    (U : Module.End R (bhmvStateSpace R A genera)) : Prop where
  mapsTo : ∀ v ∈ W, U v ∈ W
  map_apply : ∀ y, ∀ v ∈ W, U (sideRepresentation R A hd he hei heo y v) =
    sideRepresentation R A hd he hei heo (SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap f)
      (injective_puncturedMap f) (isOrientationPreserving_puncturedMap f) y) (U v)

variable {hd he hei heo W} {f f' : markedDiffeomorphismGroup o (P : Set M)}
  {U U' : Module.End R (bhmvStateSpace R A genera)}

omit [Fact (Module.finrank ℝ E = 2)] in
/-- The identity follows the identity. -/
theorem Intertwines.one : Intertwines hd he hei heo W (1 : markedDiffeomorphismGroup o (P : Set M))
    (1 : Module.End R (bhmvStateSpace R A genera)) where
  mapsTo _ hv := hv
  map_apply y v _ := by
    show sideRepresentation R A hd he hei heo y v = _
    congr 2
    exact (SkeinAlgebra.map_id_apply y).symm

omit [Fact (Module.finrank ℝ E = 2)] in
/-- Products follow products. -/
theorem Intertwines.mul (h : Intertwines hd he hei heo W f U)
    (h' : Intertwines hd he hei heo W f' U') : Intertwines hd he hei heo W (f * f') (U * U') where
  mapsTo v hv := h.mapsTo _ (h'.mapsTo v hv)
  map_apply y v hv := by
    show U (U' (sideRepresentation R A hd he hei heo y v)) = _
    rw [h'.map_apply y v hv, h.map_apply _ _ (h'.mapsTo v hv),
      ← SkeinAlgebra.map_comp_apply (contMDiff_puncturedMap f) (injective_puncturedMap f)
        (isOrientationPreserving_puncturedMap f) (contMDiff_puncturedMap f')
        (injective_puncturedMap f') (isOrientationPreserving_puncturedMap f') y]
    rfl

/-- An operator that follows a diffeomorphism conjugates the action to its transform by the quantum
representation. -/
theorem Intertwines.colouredSideAction_mul (h : Intertwines hd he hei heo W f U)
    (hf : MappingClassGroup.mk o _ f ∈ colourPreservingSubgroup o fun p => (c p : ℕ))
    (x : ColouredOperatorAlgebra o R A c) :
    colouredSideAction hW hc (colouredQuantumRepresentation o R A c ⟨_, hf⟩ x) *
        U.restrict h.mapsTo =
      U.restrict h.mapsTo * colouredSideAction hW hc x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [colouredQuantumRepresentation_apply]
  simp only [restrictClass_mk, quantumRepresentation_mk_apply]
  refine LinearMap.ext fun v => Subtype.ext ?_
  show sideRepresentation R A hd he hei heo _ (U v) = U (sideRepresentation R A hd he hei heo y v)
  exact (h.map_apply y v v.2).symm

/-- Where the `N`-th power of the representation of the class is the identity, the `N`-th power of
an operator that follows it commutes with the action. -/
theorem Intertwines.commute_pow (h : Intertwines hd he hei heo W f U)
    (hf : MappingClassGroup.mk o _ f ∈ colourPreservingSubgroup o fun p => (c p : ℕ)) {N : ℕ}
    (hN : colouredQuantumRepresentation o R A c ⟨_, hf⟩ ^ N = 1)
    (x : ColouredOperatorAlgebra o R A c) :
    Commute (U.restrict h.mapsTo ^ N) (colouredSideAction hW hc x) := by
  refine (mul_pow_eq_of_conj (colouredSideAction hW hc).toRingHom.toMonoidHom
    (fun y => h.colouredSideAction_mul hW hc hf y) hN x).symm

end Canon.QuantumRep

end
