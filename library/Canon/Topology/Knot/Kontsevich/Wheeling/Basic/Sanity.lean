import Canon.Topology.Knot.Kontsevich.Wheeling.Basic
import Canon.Topology.Knot.Kontsevich.Wheeling.Basic.Widening.ExampleStrut
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization.Sanity
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.Sanity
import Canon.Lemmas.JacobiDiagram.ThetaClass

noncomputable section

open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiAlgebra.Enlarged

variable (R : Type*) [CommRing R] (L : Type*)

/-- `p(O) = 0`: the vertex-free circle is a legless component and is killed.
Catalogue: qt-def-the-enlarged-algebra-b-of-diagrams-with-legless-components. -/
theorem legProjection_X : legProjection R L Polynomial.X = 0 := by
  refine Subtype.ext ?_
  simp [legProjection]

/-- `p(D ⊔ Oᵏ⁺¹) = 0`: any diagram beside a vertex-free circle is killed.
Catalogue: qt-def-the-enlarged-algebra-b-of-diagrams-with-legless-components. -/
theorem legProjection_mk_succ (D : JacobiDiagram (.twist 0) L) (k : ℕ) :
    legProjection R L (mk R D (k + 1)) = 0 := by
  refine Subtype.ext ?_
  simp [legProjection, mk]

/-- `p` restricts to the identity on `B`: a boundary-connected `D` (no circles) is kept.
Catalogue: qt-def-the-enlarged-algebra-b-of-diagrams-with-legless-components. -/
theorem legProjection_mk_of_bc (D : JacobiDiagram (.twist 0) L) (hD : D.IsBoundaryConnected) :
    (legProjection R L (mk R D 0) : JacobiAlgebra R L) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) := by
  have h0 : (Polynomial.aeval (0 : JacobiAlgebra R L)).restrictScalars R (mk R D 0) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) := by
    simp [mk]
  rw [legProjection, AlgHom.coe_codRestrict, AlgHom.comp_apply, h0,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  change FreeAlgebra.lift R _ (FreeAlgebra.ι R D) = _
  rw [FreeAlgebra.lift_ι_apply, if_pos hD]

/-- `p` kills a diagram with a vacuum trivalent component (not boundary connected).
Catalogue: qt-def-the-enlarged-algebra-b-of-diagrams-with-legless-components. -/
theorem legProjection_mk_of_not_bc (D : JacobiDiagram (.twist 0) L)
    (hD : ¬ D.IsBoundaryConnected) : legProjection R L (mk R D 0) = 0 := by
  have h0 : (Polynomial.aeval (0 : JacobiAlgebra R L)).restrictScalars R (mk R D 0) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) := by
    simp [mk]
  refine Subtype.ext ?_
  rw [legProjection, AlgHom.coe_codRestrict, AlgHom.comp_apply, h0,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  change FreeAlgebra.lift R _ (FreeAlgebra.ι R D) = _
  rw [FreeAlgebra.lift_ι_apply, if_neg hD]
  rfl

end JacobiAlgebra.Enlarged

namespace EnlargedClosedJacobiSpace

variable {R : Type*} [CommRing R]

/-- `D ⊔ Oᵏ` has no component with a different number `k' ≠ k` of vertex-free circles.
Catalogue: qt-def-the-enlarged-algebra-c-of-closed-diagrams. -/
theorem mk_apply_of_ne (D : JacobiDiagram 𝕎 Empty) {k k' : ℕ} (h : k' ≠ k) :
    (mk (R := R) D k) k' = 0 := by
  rw [mk, Finsupp.single_apply, if_neg (Ne.symm h)]

/-- The `k`-circle coordinate of `D ⊔ Oᵏ` is the class of `D` in `C`.
Catalogue: qt-def-the-enlarged-algebra-c-of-closed-diagrams. -/
theorem mk_apply_self (D : JacobiDiagram 𝕎 Empty) (k : ℕ) :
    (mk (R := R) D k) k = Submodule.Quotient.mk (Finsupp.single D 1) := by
  rw [mk, Finsupp.single_eq_same]

/-- AS holds in `C°`: reversing the cyclic order at one trivalent vertex changes the sign, in
every circle count.
Catalogue: qt-def-the-enlarged-algebra-c-of-closed-diagrams. -/
theorem mk_of_isAS {D D' : JacobiDiagram 𝕎 Empty} (h : JacobiDiagram.IsAS D D') (k : ℕ) :
    mk (R := R) D' k = -mk D k := by
  have hm : (Submodule.Quotient.mk (Finsupp.single D (1 : R) + .single D' 1) :
      JacobiSpace R 𝕎 Empty) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (JacobiDiagram.Relator.as rfl h))
  rw [Submodule.Quotient.mk_add] at hm
  rw [mk, mk, eq_neg_iff_add_eq_zero, ← Finsupp.single_add, add_comm, hm, Finsupp.single_zero]

end EnlargedClosedJacobiSpace

namespace JacobiDiagram

variable (R : Type*) [CommRing R]

/-- A diagram without half-edges is the empty diagram. -/
theorem eq_empty_of_ends_eq_empty {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (h : D.ends = ∅) : D = empty X Y := by
  apply JacobiDiagram.ext
  · rw [h]; rfl
  · funext e
    exact (D.pair_eq_self e).2 (by rw [h]; exact Finset.notMem_empty e)

/-- Transporting a diagram without half-edges gives the empty diagram. -/
theorem transport_of_ends_eq_empty {X X' : TangleSkeleton} {Y Y' : Type*}
    (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) (hD : D.ends = ∅) :
    transport R f D = .single (empty X' Y') 1 := by
  classical
  unfold transport ofPairing
  simp only [hD, Finset.image_empty]
  split_ifs with hh
  · congr 1
    apply eq_empty_of_ends_eq_empty
    exact hh.choose_spec.1
  · exfalso
    apply hh
    refine ⟨empty X' Y', ?_⟩
    simp [empty]

/-- `ofPairing` only reads the pairing on the given half-edges. -/
theorem ofPairing_congr {X : TangleSkeleton} {Y : Type*} (E : Finset (HalfEdge X Y))
    (p q : HalfEdge X Y → HalfEdge X Y) (hpq : ∀ e ∈ E, p e = q e) :
    ofPairing R E p = ofPairing R E q := by
  by_cases h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e
  · rw [SymmetrizationSanity.ofPairing_eq R E p h.choose h.choose_spec.1 h.choose_spec.2,
      SymmetrizationSanity.ofPairing_eq R E q h.choose h.choose_spec.1
        fun e he => (h.choose_spec.2 e he).trans (hpq e he)]
  · have h' : ¬ ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = q e :=
      fun ⟨D, h1, h2⟩ => h ⟨D, h1, fun e he => (h2 e he).trans (hpq e he).symm⟩
    unfold ofPairing
    rw [dif_neg h, dif_neg h']

/-- `transport` only reads the renaming on the half-edges of the diagram. -/
theorem transport_congr {X X' : TangleSkeleton} {Y Y' : Type*}
    (f g : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y)
    (hfg : ∀ e ∈ D.ends, f e = g e) : transport R f D = transport R g D := by
  classical
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have hinv : ∀ b, Function.invFunOn f D.ends b = Function.invFunOn g D.ends b := fun b => by
    have hp : (fun a => a ∈ (D.ends : Set (HalfEdge X Y)) ∧ f a = b) =
        fun a => a ∈ (D.ends : Set (HalfEdge X Y)) ∧ g a = b :=
      funext fun a => propext ⟨fun ⟨h1, h2⟩ => ⟨h1, hfg a h1 ▸ h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (hfg a h1).symm ▸ h2⟩⟩
    unfold Function.invFunOn
    simp only [hp]
    split_ifs <;> rfl
  unfold transport
  rw [Finset.image_congr fun e he => hfg e he]
  refine ofPairing_congr R _ _ _ fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  rw [hinv]
  have hm : Function.invFunOn g D.ends (g a) ∈ D.ends :=
    (Function.invFunOn_pos (f := g) (s := (D.ends : Set (HalfEdge X Y))) ⟨a, ha, rfl⟩).1
  exact hfg _ (SymmetrizationSanity.pair_mem D hm)

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm) (b : Module.Basis ι K L)

/-- The empty diagram has weight `1`. -/
theorem openLieWeight_empty : openLieWeight B hB hBs b (empty (.twist 0) Unit) = 1 := by
  have : IsEmpty (empty (.twist 0) Unit).ends := ⟨fun e => Finset.notMem_empty _ e.2⟩
  rw [openLieWeight, Fintype.sum_unique]
  simp [stateWeight, empty]

/-- `ρ_𝔤(O) = dim 𝔤` for the circle without vertices.
Catalogue: qt-con-extension-of-the-universal-weight-system-rho-g-to-b. -/
theorem enlargedOpenLieWeight_circle :
    enlargedOpenLieWeight B hB hBs b (.single (empty (.twist 0) Unit, 1) 1) =
      algebraMap K (SymmetricAlgebra K L) (Module.finrank K L) := by
  rw [enlargedOpenLieWeight, Finsupp.linearCombination_single, one_smul, openLieWeight_empty,
    pow_one, Algebra.smul_def, mul_one]

/-- The empty diagram with no circles (the unit of `B°`) has weight `1`.
Catalogue: qt-con-extension-of-the-universal-weight-system-rho-g-to-b. -/
theorem enlargedOpenLieWeight_one :
    enlargedOpenLieWeight B hB hBs b (.single (empty (.twist 0) Unit, 0) 1) = 1 := by
  rw [enlargedOpenLieWeight, Finsupp.linearCombination_single, one_smul, openLieWeight_empty,
    pow_zero, one_smul]

/-- The legs of the wheel `wₘ` are `0, …, m - 1`. -/
theorem wheel_legIndices (m : ℕ) : (wheel m).legIndices () = Finset.range m := by
  ext n; simp [legIndices, wheel]

end JacobiDiagram

namespace JacobiDiagram.WheelingSanity

open JacobiDiagram JacobiDiagram.SymmetrizationSanity

variable {K R : Type*} [CommRing K] [CommRing R] (g : K →+* R)

/-- Change of coefficients along `g`, on the free module with basis `α`. -/
def bc (α : Type*) : (α →₀ K) →+ (α →₀ R) :=
  Finsupp.mapRange.addMonoidHom g.toAddMonoidHom

theorem bc_single {α : Type*} (a : α) (c : K) : bc g α (.single a c) = .single a (g c) := by
  simp [bc]

theorem bc_single_one {α : Type*} (a : α) : bc g α (.single a 1) = .single a 1 := by
  simp [bc_single]

variable {X X' : TangleSkeleton} {Y Y' : Type*}

theorem bc_ofPairing (E : Finset (HalfEdge X Y)) (p : HalfEdge X Y → HalfEdge X Y) :
    bc g _ (ofPairing K E p) = ofPairing R E p := by
  unfold ofPairing
  split_ifs <;> simp [bc_single_one]

theorem bc_transport (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) :
    bc g _ (transport K f D) = transport R f D :=
  bc_ofPairing g _ _

/-- The tadpole with its foot a leg, in `B`. -/
abbrev tadpoleB : JacobiDiagram (.twist 0) Unit := tadpole (.leg () 0) rfl

theorem symmetrizationSanity_strut : SymmetrizationSanity.strut = JacobiDiagram.strut := by
  apply JacobiDiagram.ext
  · rfl
  · funext e
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, _ | _ | n⟩ | ⟨j, t⟩ <;>
      simp [SymmetrizationSanity.strut, edge, JacobiDiagram.strut, Equiv.swap_apply_of_ne_of_ne]

theorem tadpoleB_legIndices : tadpoleB.legIndices () = {0} := by
  ext n; simp [legIndices, tadpoleB, tadpole]

theorem mk_tadpoleB_eq_zero :
    (Submodule.Quotient.mk (.single tadpoleB 1) : JacobiSpace ℂ (.twist 0) Unit) = 0 := by
  have hm : Finsupp.single tadpoleB (1 : ℂ) + .single tadpoleB 1
      ∈ Submodule.span ℂ {r : JacobiDiagram (.twist 0) Unit →₀ ℂ | Relator ℂ true r} :=
    Submodule.subset_span (Relator.as rfl (isAS_tadpole _ _))
  have h : (Submodule.Quotient.mk (Finsupp.single tadpoleB (1 : ℂ) + .single tadpoleB 1) :
      JacobiSpace ℂ (.twist 0) Unit) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hm
  rw [Submodule.Quotient.mk_add, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

end JacobiDiagram.WheelingSanity

namespace JacobiDiagram

variable (R : Type*) [CommRing R]

/-- The other half of a half-edge of a diagram is again a half-edge of the diagram. -/
theorem pair_mem_ends_of_mem_wheeling {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {e : HalfEdge X Y} (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra h
  have h' := (D.pair_eq_self (D.pair e)).2 h
  rw [D.pair_pair] at h'
  exact (D.pair_eq_self e).1 h'.symm he

end JacobiDiagram

namespace JacobiAlgebra.Enlarged

/-! ### The diagram `D ⊔ Oᵏ` of `B°`: disjoint union, unit, circles -/

section Mk

variable (R : Type*) [CommRing R] {L : Type*}

/-- The product of `B°` is the disjoint union: `(D ⊔ Oᵏ) · (E ⊔ Oˡ) = (D ⊔ E) ⊔ Oᵏ⁺ˡ`. -/
theorem mk_mul_mk {D E F : JacobiDiagram (.twist 0) L} (h : JacobiDiagram.IsDisjUnion D E F)
    (k l : ℕ) : mk R D k * mk R E l = mk R F (k + l) := by
  rw [mk, mk, mk, mul_mul_mul_comm, ← Polynomial.C_mul, ← map_mul, ← pow_add,
    RingQuot.mkAlgHom_rel R (JacobiDiagram.AlgRel.union h)]

/-- A diagram without half-edges and without circles is the unit of `B°`. -/
theorem mk_zero_of_ends_eq_empty {D : JacobiDiagram (.twist 0) L} (h : D.ends = ∅) :
    mk R D 0 = 1 := by
  rw [mk, pow_zero, mul_one, RingQuot.mkAlgHom_rel R (JacobiDiagram.AlgRel.empty h), map_one,
    Polynomial.C_1]

/-- The empty diagram is the unit of `B°`. -/
theorem mk_empty_zero : mk R (JacobiDiagram.empty (.twist 0) L) 0 = 1 :=
  mk_zero_of_ends_eq_empty R rfl

/-- One vertex-free circle, and nothing else, is the variable `X`. -/
theorem mk_empty_one : mk R (JacobiDiagram.empty (.twist 0) L) 1 = Polynomial.X := by
  have h := mk_empty_zero R (L := L)
  rw [mk, pow_zero, mul_one] at h
  rw [mk, h, one_mul, pow_one]

/-- `D ⊔ Oᵏ` is the product of `D` and `k` copies of the circle. -/
theorem mk_eq_mk_zero_mul_pow (D : JacobiDiagram (.twist 0) L) (k : ℕ) :
    mk R D k = mk R D 0 * mk R (JacobiDiagram.empty (.twist 0) L) 1 ^ k := by
  rw [mk_empty_one, mk, mk, pow_zero, mul_one]

/-- The number of circles is the degree in `X`: the coefficient of `D ⊔ Oᵏ` at `Oˡ` is the class
of `D` for `l = k` and zero otherwise. -/
theorem coeff_mk (D : JacobiDiagram (.twist 0) L) (k l : ℕ) :
    (mk R D k).coeff l = if l = k then
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) else 0 := by
  rw [mk, Polynomial.coeff_C_mul_X_pow]

/-- The circle is not a graph: over a nontrivial ring, the vertex-free circle `O` differs from
every diagram `D ⊔ O⁰` without circles, in particular from every legless graph such as the theta
graph. -/
theorem mk_empty_one_ne_mk_zero [Nontrivial R] (D : JacobiDiagram (.twist 0) Unit) :
    mk R (JacobiDiagram.empty (.twist 0) Unit) 1 ≠ mk R D 0 := by
  intro h
  have h1 := congrArg (fun q => Polynomial.coeff q 1) h
  simp only [mk_empty_one, Polynomial.coeff_X_one, coeff_mk, one_ne_zero, if_false] at h1
  have h2 : RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit)
      (FreeAlgebra.ι R JacobiDiagram.strut) = 0 := by
    rw [← mul_one (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) _), h1, mul_zero]
  exact WheelingEnlargedExample.mk_strut_ne_zero R h2

/-- The empty diagram is not the circle: over a nontrivial ring the unit `∅ ⊔ O⁰` of `B°` differs
from the variable `X`. -/
theorem mk_empty_zero_ne_X [Nontrivial R] :
    mk R (JacobiDiagram.empty (.twist 0) Unit) 0 ≠ Polynomial.X := by
  have := WheelingEnlargedExample.enlarged_nontrivial R
  rw [mk_empty_zero]
  intro h
  have h1 := congrArg (fun q => Polynomial.coeff q 1) h
  simp only [Polynomial.coeff_one, Polynomial.coeff_X_one, one_ne_zero, if_false] at h1
  have h2 : (1 : JacobiAlgebra.Enlarged R Unit) = 0 := by
    rw [← Polynomial.C_1, ← h1, Polynomial.C_0]
  exact one_ne_zero h2

end Mk

/-! ### The projection `p : B° → B`: the components without legs are killed -/

section LegProjection

variable (R : Type*) [CommRing R] (L : Type*)

open Classical in
/-- On a diagram without circles, `p` is that diagram when each of its components has a leg and
zero otherwise. -/
theorem legProjection_C (D : JacobiDiagram (.twist 0) L) :
    (legProjection R L (Polynomial.C
        (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D))) : JacobiAlgebra R L) =
      if D.IsBoundaryConnected then
        RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) else 0 := by
  have hm : mk R D 0 = Polynomial.C
      (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D)) := by simp [mk]
  rw [← hm]
  split_ifs with h
  · exact legProjection_mk_of_bc R L D h
  · rw [legProjection_mk_of_not_bc R L D h]; rfl

open Classical in
/-- `p` is the only algebra map `B° → B` which kills the vertex-free circle `O` and, on the
diagrams without circles, keeps those with a leg in every component and kills the others. -/
theorem eq_legProjection {φ : Enlarged R L →ₐ[R] leggedSubalgebra R L}
    (hX : φ Polynomial.X = 0)
    (hC : ∀ D, (φ (Polynomial.C
        (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D))) :
          JacobiAlgebra R L) =
      if D.IsBoundaryConnected then
        RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) else 0) :
    φ = legProjection R L := by
  let c : JacobiAlgebra R L →ₐ[R] Enlarged R L := IsScalarTower.toAlgHom R _ _
  have hc : φ.comp c = (legProjection R L).comp c := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext D
    exact Subtype.ext ((hC D).trans (legProjection_C R L D).symm)
  have h : (φ : Enlarged R L →+* leggedSubalgebra R L) = (legProjection R L : _ →+* _) :=
    Polynomial.ringHom_ext (fun a => DFunLike.congr_fun hc a)
      (by simp [hX, legProjection_X])
  exact AlgHom.ext fun x => RingHom.congr_fun h x

/-- `p` restricts to the identity of `B`; in particular its image is all of `B`. -/
theorem legProjection_C_of_mem (b : leggedSubalgebra R L) :
    legProjection R L (Polynomial.C (b : JacobiAlgebra R L)) = b := by
  refine Subtype.ext ?_
  obtain ⟨a, ha⟩ := b
  show (legProjection R L (Polynomial.C a) : JacobiAlgebra R L) = a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [legProjection_C, if_pos hD]
  | algebraMap r =>
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  | add x y _ _ hx hy => rw [Polynomial.C_add, map_add, Subalgebra.coe_add, hx, hy]
  | mul x y _ _ hx hy => rw [Polynomial.C_mul, map_mul, Subalgebra.coe_mul, hx, hy]

/-- `p` is onto `B`. -/
theorem legProjection_surjective : Function.Surjective (legProjection R L) := fun b =>
  ⟨_, legProjection_C_of_mem R L b⟩

/-- The theta graph has no leg: `p` kills it, with any number of circles beside it. -/
theorem legProjection_mk_theta (k : ℕ) :
    legProjection R Unit (mk R JacobiDiagram.thetaGraph k) = 0 := by
  cases k with
  | zero =>
    exact legProjection_mk_of_not_bc R Unit _ JacobiDiagram.not_isBoundaryConnected_thetaGraph
  | succ k => exact legProjection_mk_succ R Unit _ k

/-- Over a ring in which `6 ≠ 0` the class of the theta graph is not zero in `B°`, its `so(3)`
weight being `6`, and `p` kills it: `p` does more than set the vertex-free circle to zero. -/
theorem mk_theta_ne_zero_and_legProjection_eq_zero (h6 : (6 : R) ≠ 0) :
    mk R JacobiDiagram.thetaGraph 0 ≠ 0 ∧
      legProjection R Unit (mk R JacobiDiagram.thetaGraph 0) = 0 := by
  refine ⟨fun h => ?_, legProjection_mk_theta R 0⟩
  refine JacobiDiagram.mkAlgHom_thetaGraph_ne_zero R h6 ?_
  simpa [mk] using h

/-- The strut is a single component with two legs: `p` keeps it, and its class is not zero over
a nontrivial ring; beside a vertex-free circle it is killed. -/
theorem legProjection_mk_strut [Nontrivial R] :
    legProjection R Unit (mk R JacobiDiagram.strut 0) ≠ 0 ∧
      legProjection R Unit (mk R JacobiDiagram.strut 1) = 0 :=
  ⟨WheelingEnlargedExample.legProjection_mk_strut_zero_ne_zero R,
    WheelingEnlargedExample.legProjection_mk_strut_one R⟩

/-- `p` is not injective over a nontrivial ring: the strut beside one circle is not zero in
`B°` and is killed. -/
theorem exists_ne_zero_legProjection_eq_zero [Nontrivial R] :
    ∃ x : Enlarged R Unit, x ≠ 0 ∧ legProjection R Unit x = 0 :=
  ⟨mk R JacobiDiagram.strut 1, WheelingEnlargedExample.mk_strut_one_ne_zero R,
    WheelingEnlargedExample.legProjection_mk_strut_one R⟩

end LegProjection

end JacobiAlgebra.Enlarged
