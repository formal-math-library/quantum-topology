import Canon.Skein.Teichmuller.ChekhovFock.Graph
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

noncomputable section

open Complex Filter Topology CombinatorialMap
open scoped ContDiff

namespace ChekhovFockGraphSanity

/-- The theta graph with rotation `i ↦ i + s` at its second vertex. -/
def theta (s : Fin 3) : CombinatorialMap where
  H := Fin 3 × Fin 2
  rot := Equiv.prodCongrLeft fun v => Equiv.addRight (if v = 0 then 1 else s)
  opp := Equiv.prodCongrRight fun _ => Equiv.addRight 1
  opp_opp := by decide
  opp_ne := by decide

/-- `rot` of `theta s`. -/
theorem theta_rot (s i : Fin 3) (v : Fin 2) :
    (theta s).rot (i, v) = (i + if v = 0 then 1 else s, v) := rfl

/-- `opp` of `theta s`. -/
theorem theta_opp (s i : Fin 3) (v : Fin 2) : (theta s).opp (i, v) = (i, v + 1) := rfl

/-- Two half-edges of `theta s` lie on the same edge iff they have the same label. -/
theorem theta_edge_eq_iff (s : Fin 3) (p q : (theta s).H) :
    (theta s).edge p = (theta s).edge q ↔ p.1 = q.1 := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := (Quotient.exact h : (theta s).opp.SameCycle p q).exists_pow_eq'
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih
  · intro h
    obtain ⟨i, v⟩ := p
    obtain ⟨j, w⟩ := q
    obtain rfl : i = j := h
    apply Quotient.sound
    show (theta s).opp.SameCycle (i, v) (i, w)
    fin_cases v <;> fin_cases w
    · exact .refl _ _
    · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    · exact .refl _ _

/-- `theta_edge_eq_iff` on pairs, in the form `simp` matches. -/
theorem theta_edge_mk_eq_iff (s i j : Fin 3) (v w : Fin 2) :
    (theta s).edge (i, v) = (theta s).edge (j, w) ↔ i = j :=
  theta_edge_eq_iff s (i, v) (j, w)

open Classical in
/-- The Weil–Petersson bracket of `theta s` counted on labels. -/
theorem theta_weilPetersson (s a b : Fin 3) :
    (theta s).weilPetersson ((theta s).edge (a, 0)) ((theta s).edge (b, 0)) =
      ((Finset.univ.filter fun h : Fin 3 × Fin 2 => h.1 = a ∧ ((theta s).rot h).1 = b).card : ℤ) -
        (Finset.univ.filter fun h : Fin 3 × Fin 2 => h.1 = b ∧ ((theta s).rot h).1 = a).card := by
  rw [weilPetersson]
  congr 2 <;> exact congrArg Finset.card (Finset.filter_congr fun h _ =>
    and_congr (theta_edge_eq_iff _ _ _) (theta_edge_eq_iff _ _ _))

/-- Test (the values `±4πiħ` of (5)): on the once-punctured torus `{z_0, z_1} = 2`.
Catalogue: qt-def-quantum-torus-algebra-associated-to-a-graph-chekhov-fock-alg. -/
theorem torus_weilPetersson :
    (theta 1).weilPetersson ((theta 1).edge (0, 0)) ((theta 1).edge (1, 0)) = 2 := by
  rw [theta_weilPetersson]; decide

/-- Degenerate: the thrice-punctured sphere has zero Weil–Petersson bracket, `{z_0, z_1} = 0`.
Catalogue: qt-def-quantum-torus-algebra-associated-to-a-graph-chekhov-fock-alg. -/
theorem pants_weilPetersson :
    (theta 2).weilPetersson ((theta 2).edge (0, 0)) ((theta 2).edge (1, 0)) = 0 := by
  rw [theta_weilPetersson]; decide

/-- The relation (5) read off `T^ħ(theta s)` for the edges `0`, `1`. -/
theorem theta_gen_mul (s : Fin 3) (ħ : ℝ) :
    (theta s).chekhovFockGen ħ ((theta s).edge (0, 0)) *
        (theta s).chekhovFockGen ħ ((theta s).edge (1, 0)) =
      (theta s).chekhovFockGen ħ ((theta s).edge (1, 0)) *
          (theta s).chekhovFockGen ħ ((theta s).edge (0, 0)) + algebraMap ℂ _
        (((2 * Real.pi * ħ * (theta s).weilPetersson ((theta s).edge (0, 0))
          ((theta s).edge (1, 0)) : ℝ) : ℂ) * I) := by
  simpa only [chekhovFockGen, map_add, map_mul, AlgHom.commutes] using
    RingQuot.mkAlgHom_rel ℂ (s := (theta s).ChekhovFockRel ħ) ⟨_, _, rfl, rfl⟩

/-- In `T^ħ` of the once-punctured torus, `[Z_0, Z_1] = 4πiħ`.
Catalogue: qt-def-quantum-torus-algebra-associated-to-a-graph-chekhov-fock-alg. -/
theorem torus_commutator (ħ : ℝ) :
    (theta 1).chekhovFockGen ħ ((theta 1).edge (0, 0)) *
        (theta 1).chekhovFockGen ħ ((theta 1).edge (1, 0)) -
      (theta 1).chekhovFockGen ħ ((theta 1).edge (1, 0)) *
        (theta 1).chekhovFockGen ħ ((theta 1).edge (0, 0)) =
      algebraMap ℂ _ (4 * Real.pi * ħ * I) := by
  rw [theta_gen_mul, add_sub_cancel_left, torus_weilPetersson]
  congr 1; push_cast; ring

/-- Degenerate: `T^ħ` of the thrice-punctured sphere is commutative on `Z_0`, `Z_1`.
Catalogue: qt-def-quantum-torus-algebra-associated-to-a-graph-chekhov-fock-alg. -/
theorem pants_commute (ħ : ℝ) :
    (theta 2).chekhovFockGen ħ ((theta 2).edge (0, 0)) *
        (theta 2).chekhovFockGen ħ ((theta 2).edge (1, 0)) =
      (theta 2).chekhovFockGen ħ ((theta 2).edge (1, 0)) *
        (theta 2).chekhovFockGen ħ ((theta 2).edge (0, 0)) := by
  rw [theta_gen_mul, pants_weilPetersson]; simp

/-- Characterisation (6): the `∗` is conjugate-linear and fixes `Z_α`, so `(i Z_α)^* = -i Z_α`.
Catalogue: qt-def-quantum-torus-algebra-associated-to-a-graph-chekhov-fock-alg. -/
theorem star_I_smul_gen (Γ : CombinatorialMap) (ħ : ℝ) (α : Γ.Edge) :
    star (I • Γ.chekhovFockGen ħ α) = -(I • Γ.chekhovFockGen ħ α) := by
  let : Algebra ℂ (Γ.ChekhovFockAlgebra ħ)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have hg : ChekhovFockAlgebra.starRingHom Γ ħ (Γ.chekhovFockGen ħ α) =
      MulOpposite.op (Γ.chekhovFockGen ħ α) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hs : star (Γ.chekhovFockGen ħ α) = Γ.chekhovFockGen ħ α := congrArg MulOpposite.unop hg
  rw [star_smul, hs, ← starRingEnd_apply, conj_I]
  exact neg_smul I (Γ.chekhovFockGen ħ α)

/-- The images (7) for the flip of the once-punctured torus at `(0, 0)`: `Z ↦ -Z`, the edge
`A = C` gets `2φ(Z)`, the edge `B = D` gets `-2φ(-Z)`.
Catalogue: qt-def-quantum-flip-morphism-on-generators. -/
theorem torus_flipImage {ħ : ℝ} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    (ι : (theta 1).ChekhovFockAlgebra ħ →⋆ₐ[ℂ] B) (p m : B) :
    (theta 1).quantumFlipImage (0, 0) ι p m ((theta 1).edge (0, 0)) =
        -ι ((theta 1).chekhovFockGen ħ ((theta 1).edge (0, 0))) ∧
      (theta 1).quantumFlipImage (0, 0) ι p m ((theta 1).edge (1, 0)) =
        ι ((theta 1).chekhovFockGen ħ ((theta 1).edge (1, 0))) + (2 : ℂ) • p ∧
      (theta 1).quantumFlipImage (0, 0) ι p m ((theta 1).edge (2, 0)) =
        ι ((theta 1).chekhovFockGen ħ ((theta 1).edge (2, 0))) - (2 : ℂ) • m := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [quantumFlipImage, theta_edge_mk_eq_iff, theta_rot, theta_opp]

/-- The relation (5) of `T^ħ(Γ)` for any `Γ` and edges `α`, `β`. -/
theorem chekhovFockGen_mul (Γ : CombinatorialMap) (ħ : ℝ) (α β : Γ.Edge) :
    Γ.chekhovFockGen ħ α * Γ.chekhovFockGen ħ β = Γ.chekhovFockGen ħ β * Γ.chekhovFockGen ħ α +
      algebraMap ℂ _ (((2 * Real.pi * ħ * Γ.weilPetersson α β : ℝ) : ℂ) * I) := by
  simpa only [chekhovFockGen, map_add, map_mul, AlgHom.commutes] using
    RingQuot.mkAlgHom_rel ℂ (s := Γ.ChekhovFockRel ħ) ⟨α, β, rfl, rfl⟩

/-- Characterisation (the normalisation of (5)): if `[a, b] = 2πiħ c` for every `ħ > 0`, then
`{a, b} = c` in `A_0`.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.bracket_eq_of_commutator {G : Type*} [Group G]
    {M : Type*} [MulAction G M] {F : StarSubalgebra ℂ (M → ℂ)} {P : PoissonAlgebra ℂ F} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (Q : EquivariantDeformationQuantization G F P V) (a b c : V)
    (h : ∀ ħ : ℝ, 0 < ħ → Q.mul ħ a b - Q.mul ħ b a = (((2 * Real.pi * ħ : ℝ) : ℂ) * I) • c) :
    Q.classical.symm (P.bracket (Q.classical a) (Q.classical b)) = c := by
  refine sub_eq_zero.1 (Q.eq_zero_of_forms _ fun ℓ => ?_)
  have h2 : Tendsto (fun ħ : ℝ => (ℓ : Module.Dual ℂ V) ((((2 * Real.pi * ħ : ℝ) : ℂ) * I)⁻¹ •
      (Q.mul ħ a b - Q.mul ħ b a))) (𝓝[>] 0) (𝓝 ((ℓ : Module.Dual ℂ V) c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hne : (((2 * Real.pi * ħ : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero
      (ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Set.mem_Ioi.mp hħ).ne')) I_ne_zero
    rw [h ħ hħ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [map_sub, tendsto_nhds_unique (Q.bracket ℓ a b) h2, sub_self]

/-- Characterisation (condition (1)): `A_0` is commutative, being isomorphic to functions on `M`.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.mul_zero_comm {G : Type*} [Group G] {M : Type*}
    [MulAction G M] {F : StarSubalgebra ℂ (M → ℂ)} {P : PoissonAlgebra ℂ F} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (Q : EquivariantDeformationQuantization G F P V) (a b : V) :
    Q.mul 0 a b = Q.mul 0 b a :=
  Q.classical.injective (by rw [Q.classical_mul, Q.classical_mul, mul_comm])

/-- Degenerate (`ħ = 0`): an action by outer automorphisms of the commutative `A_0` is an action.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.act_zero_mul {G : Type*} [Group G] {M : Type*}
    [MulAction G M] {F : StarSubalgebra ℂ (M → ℂ)} {P : PoissonAlgebra ℂ F} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (Q : EquivariantDeformationQuantization G F P V) (g h : G)
    (a : V) :
    Q.act 0 (g * h) a = Q.act 0 g (Q.act 0 h a) := by
  obtain ⟨u, v, huv, -, hact⟩ := Q.act_mul_act 0 le_rfl g h
  rw [hact, EquivariantDeformationQuantization.mul_zero_comm Q u, Q.mul_assoc 0 le_rfl, huv,
    (Q.one_mul_one 0 le_rfl _).2]

/-- A sequence converging against every linear form spans a finite-dimensional space. -/
theorem finiteDimensional_span_range {V : Type*} [AddCommGroup V] [Module ℂ V] {v : ℕ → V} {w : V}
    (h : ∀ ℓ : Module.Dual ℂ V, Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ w))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := by
  obtain ⟨b, hbv, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range v)
  rw [← hspan]
  refine FiniteDimensional.span_of_finite ℂ (by_contra fun hb => ?_)
  let e := Set.Infinite.natEmbedding b hb
  have he : LinearIndependent ℂ fun n => (e n : V) := hli.comp _ e.injective
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ V, ∀ n, ℓ (e n) = n := by
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
      (Finsupp.linearCombination ℂ fun n => (e n : V)) (LinearMap.ker_eq_bot.2 he)
    refine ⟨(Finsupp.linearCombination ℂ fun n : ℕ => (n : ℂ)) ∘ₗ p, fun n => ?_⟩
    have := LinearMap.congr_fun hp (Finsupp.single n 1)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
    rw [LinearMap.comp_apply, this, Finsupp.linearCombination_single, one_smul]
  obtain ⟨C, hC⟩ := (h ℓ).norm.bddAbove_range
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨m, hm⟩ := hbv (e n).2
  have := hC ⟨m, rfl⟩
  simp only [hm, hℓ, norm_natCast] at this
  exact absurd hn this.not_gt

/-- If `L n → L'` pointwise and `v n → w` against every linear form, then `L n (v n) → L' w`. -/
theorem tendsto_dual_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℕ → Module.Dual ℂ V}
    {L' : Module.Dual ℂ V} {v : ℕ → V} {w : V}
    (hL : ∀ x, Tendsto (fun n => L n x) atTop (𝓝 (L' x)))
    (h : ∀ ℓ : Module.Dual ℂ V, Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ w))) :
    Tendsto (fun n => L n (v n)) atTop (𝓝 (L' w)) := by
  have := finiteDimensional_span_range h
  let W := Submodule.span ℂ (Set.range v)
  let B := Module.finBasis ℂ W
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let x := fun i => B.coord i ∘ₗ p
  have hv (n : ℕ) : v n = ∑ i, x i (v n) • (B i : V) := by
    have h1 : p (v n) = ⟨v n, Submodule.subset_span ⟨n, rfl⟩⟩ :=
      LinearMap.congr_fun hp (⟨v n, Submodule.subset_span ⟨n, rfl⟩⟩ : W)
    have := congrArg W.subtype (B.sum_repr ⟨v n, Submodule.subset_span ⟨n, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    simp only [x, LinearMap.comp_apply, h1, Module.Basis.coord_apply, this]
  have hs (K : ℕ → Module.Dual ℂ V) (K' : Module.Dual ℂ V)
      (hK : ∀ x, Tendsto (fun n => K n x) atTop (𝓝 (K' x))) :
      Tendsto (fun n => K n (v n)) atTop (𝓝 (K' (∑ i, x i w • (B i : V)))) := by
    have h1 (n : ℕ) : K n (v n) = ∑ i, x i (v n) * K n (B i : V) := by
      conv_lhs => rw [hv n]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [h1, map_sum, map_smul, smul_eq_mul]
    exact tendsto_finsetSum _ fun i _ => (h (x i)).mul (hK _)
  have hw : w = ∑ i, x i w • (B i : V) := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    rw [map_sub, tendsto_nhds_unique (h ℓ) (hs (fun _ => ℓ) ℓ fun _ => tendsto_const_nhds), sub_self]
  rw [hw]
  exact hs L L' hL

section Equivariance

variable {G : Type*} [Group G] {M : Type*} [MulAction G M] {F : StarSubalgebra ℂ (M → ℂ)}
  {P : PoissonAlgebra ℂ F} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Characterisation (equivariance): if all linear forms are smooth, `G` preserves the Poisson
bracket of `M`; so no group reversing the bracket has such a quantization.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.bracket_smul
    (Q : EquivariantDeformationQuantization G F P V) (hQ : Q.forms = ⊤) (g : G) {a b a' b' : F}
    (ha : ∀ x, (a' : M → ℂ) x = (a : M → ℂ) (g⁻¹ • x))
    (hb : ∀ x, (b' : M → ℂ) x = (b : M → ℂ) (g⁻¹ • x)) (x : M) :
    (P.bracket a' b' : M → ℂ) x = (P.bracket a b : M → ℂ) (g⁻¹ • x) := by
  obtain ⟨a, rfl⟩ := Q.classical.surjective a
  obtain ⟨b, rfl⟩ := Q.classical.surjective b
  obtain rfl : a' = Q.classical (Q.act 0 g a) :=
    Subtype.ext (funext fun x => (ha x).trans (Q.classical_act g a x).symm)
  obtain rfl : b' = Q.classical (Q.act 0 g b) :=
    Subtype.ext (funext fun x => (hb x).trans (Q.classical_act g b x).symm)
  suffices h : Q.classical.symm (P.bracket (Q.classical (Q.act 0 g a))
      (Q.classical (Q.act 0 g b))) =
        Q.act 0 g (Q.classical.symm (P.bracket (Q.classical a) (Q.classical b))) by
    rw [(LinearEquiv.symm_apply_eq _).1 h, Q.classical_act, LinearEquiv.apply_symm_apply]
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  let c (ħ : ℝ) : ℂ := (((2 * Real.pi * ħ : ℝ) : ℂ) * I)⁻¹
  let T (ħ : ℝ) : V →ₗ[ℂ] V →ₗ[ℂ] V := c ħ • (Q.mul ħ - (Q.mul ħ).flip)
  let T' : V →ₗ[ℂ] V →ₗ[ℂ] V := (P.bracket.compl₁₂ Q.classical.toLinearMap
    Q.classical.toLinearMap).compr₂ Q.classical.symm.toLinearMap
  have hT (ℓ : Module.Dual ℂ V) (a b : V) :
      Tendsto (fun n : ℕ => ℓ (T (1 / ((n : ℝ) + 1)) a b)) atTop (𝓝 (ℓ (T' a b))) :=
    (Q.bracket ⟨ℓ, hQ ▸ trivial⟩ a b).comp hu
  have hg (ℓ : Module.Dual ℂ V) (a : V) := (Q.tendsto_act ⟨ℓ, hQ ▸ trivial⟩ g a).comp hu
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have h1 : Tendsto (fun n : ℕ => ℓ (T (1 / ((n : ℝ) + 1)) (Q.act (1 / ((n : ℝ) + 1)) g a)
      (Q.act (1 / ((n : ℝ) + 1)) g b))) atTop (𝓝 (ℓ (T' (Q.act 0 g a) (Q.act 0 g b)))) :=
    tendsto_dual_apply (L := fun n => ℓ ∘ₗ (T (1 / ((n : ℝ) + 1))).flip
        (Q.act (1 / ((n : ℝ) + 1)) g b)) (L' := ℓ ∘ₗ T'.flip (Q.act 0 g b))
      (fun x => tendsto_dual_apply (L := fun n => ℓ ∘ₗ T (1 / ((n : ℝ) + 1)) x)
        (L' := ℓ ∘ₗ T' x) (fun y => hT ℓ x y) fun ℓ => hg ℓ b) fun ℓ => hg ℓ a
  have h2 : Tendsto (fun n : ℕ => ℓ (Q.act (1 / ((n : ℝ) + 1)) g (T (1 / ((n : ℝ) + 1)) a b)))
      atTop (𝓝 (ℓ (Q.act 0 g (T' a b)))) :=
    tendsto_dual_apply (L := fun n => ℓ ∘ₗ (Q.act (1 / ((n : ℝ) + 1)) g).toLinearMap)
      (L' := ℓ ∘ₗ (Q.act 0 g).toLinearMap) (fun x => hg ℓ x) fun ℓ => hT ℓ a b
  have h3 (n : ℕ) : ℓ (T (1 / ((n : ℝ) + 1)) (Q.act (1 / ((n : ℝ) + 1)) g a)
      (Q.act (1 / ((n : ℝ) + 1)) g b)) =
        ℓ (Q.act (1 / ((n : ℝ) + 1)) g (T (1 / ((n : ℝ) + 1)) a b)) := by
    have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    simp only [T, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply, map_smul,
      map_sub, Q.act_mul _ hn]
  simp only [h3] at h1
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique h1 h2

/-- Near `ħ = 0` the action is no more trivial than on `A_0`: if `g` moves `a` in `A_0`, it moves
`a` in `A_ħ` for every small `ħ > 0`.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.eventually_act_ne
    (Q : EquivariantDeformationQuantization G F P V) (g : G) (a : V) (h : Q.act 0 g a ≠ a) :
    ∀ᶠ ħ in 𝓝[>] 0, Q.act ħ g a ≠ a := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Q.forms, (ℓ : Module.Dual ℂ V) (Q.act 0 g a - a) ≠ 0 := by
    by_contra! h'
    exact h (sub_eq_zero.1 (Q.eq_zero_of_forms _ h'))
  rw [map_sub, sub_ne_zero] at hℓ
  exact ((Q.tendsto_act ℓ g a).eventually_ne hℓ).mono fun ħ h h' => h (by rw [h'])

/-- Near `ħ = 0` the `∗` is close to that of `A_0`: if `a` is not self-adjoint in `A_0`, it is not
in `A_ħ` for small `ħ > 0`.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.eventually_star_ne
    (Q : EquivariantDeformationQuantization G F P V) (a : V) (h : Q.star 0 a ≠ a) :
    ∀ᶠ ħ in 𝓝[>] 0, Q.star ħ a ≠ a := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Q.forms, (ℓ : Module.Dual ℂ V) (Q.star 0 a - a) ≠ 0 := by
    by_contra! h'
    exact h (sub_eq_zero.1 (Q.eq_zero_of_forms _ h'))
  rw [map_sub, sub_ne_zero] at hℓ
  exact ((Q.tendsto_star ℓ a).eventually_ne hℓ).mono fun ħ h h' => h (by rw [h'])

end Equivariance

/-- A product of functions that depends on a number `ħ`: at the point `some n` the part that
vanishes at `none` is multiplied with the factor `e^{ħ n}`. -/
def growingMul (ħ : ℝ) : (Option ℕ → ℂ) →ₗ[ℂ] (Option ℕ → ℂ) →ₗ[ℂ] (Option ℕ → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun a b x => a x * b x + (Complex.exp (ħ * (x.getD 0 : ℕ)) - 1) *
      ((a x - a none) * (b x - b none)))
    (fun a a' b => by ext x; simp only [Pi.add_apply]; ring)
    (fun c a b => by ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b b' => by ext x; simp only [Pi.add_apply]; ring)
    (fun c a b => by ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem growingMul_apply (ħ : ℝ) (a b : Option ℕ → ℂ) (x : Option ℕ) :
    growingMul ħ a b x = a x * b x + (Complex.exp (ħ * (x.getD 0 : ℕ)) - 1) *
      ((a x - a none) * (b x - b none)) := rfl

theorem growingMul_comm (ħ : ℝ) (a b : Option ℕ → ℂ) : growingMul ħ a b = growingMul ħ b a := by
  ext x; rw [growingMul_apply, growingMul_apply]; ring

/-- The products of two elements for all `ħ` in an interval can span a space of infinite
dimension, as those of smooth functions do.
Catalogue: qt-def-equivariant-deformation-quantization. -/
theorem EquivariantDeformationQuantization.exists_infinite_span :
    ∃ (P : PoissonAlgebra ℂ (⊤ : StarSubalgebra ℂ (Option ℕ → ℂ)))
      (Q : EquivariantDeformationQuantization (⊥ : Subgroup (Equiv.Perm (Option ℕ))) ⊤ P
        (Option ℕ → ℂ)) (a : Option ℕ → ℂ),
      ¬ FiniteDimensional ℂ (Submodule.span ℂ ((fun ħ => Q.mul ħ a a) '' Set.Icc 0 1)) := by
  let P : PoissonAlgebra ℂ (⊤ : StarSubalgebra ℂ (Option ℕ → ℂ)) :=
    { bracket := 0, bracket_self _ := rfl, jacobi _ _ _ := by simp, leibniz _ _ _ := by simp }
  have h1 (g : (⊥ : Subgroup (Equiv.Perm (Option ℕ)))) : g = 1 := Subsingleton.elim _ _
  have hone (ħ : ℝ) (a : Option ℕ → ℂ) : growingMul ħ 1 a = a ∧ growingMul ħ a 1 = a := by
    constructor <;> ext x <;> simp [growingMul_apply]
  let Q : EquivariantDeformationQuantization (⊥ : Subgroup (Equiv.Perm (Option ℕ))) ⊤ P
      (Option ℕ → ℂ) :=
    { mul := growingMul
      one := 1
      star _ := starLinearEquiv ℂ (A := Option ℕ → ℂ)
      mul_assoc ħ _ a b c := by ext x; simp only [growingMul_apply]; ring
      one_mul_one ħ _ := hone ħ
      star_star _ _ := star_star
      star_mul ħ _ a b := by
        ext x
        have h : (starRingEnd ℂ) (Complex.exp (ħ * (x.getD 0 : ℕ))) =
            Complex.exp (ħ * (x.getD 0 : ℕ)) := by
          rw [← Complex.exp_conj, map_mul, conj_ofReal, map_natCast]
        change (starRingEnd ℂ) (growingMul ħ a b x) = growingMul ħ (fun x => (starRingEnd ℂ) (b x))
          (fun x => (starRingEnd ℂ) (a x)) x
        simp only [growingMul_apply, map_add, map_mul, map_sub, map_one, h]
        ring
      forms := Submodule.span ℂ (Set.range fun x => LinearMap.proj (R := ℂ) x)
      eq_zero_of_forms a h := funext fun x => h ⟨_, Submodule.subset_span ⟨x, rfl⟩⟩
      smooth := by
        rintro ⟨ℓ, hℓ⟩ a b
        refine ContDiff.contDiffOn ?_
        change ContDiff ℝ ∞ fun ħ => ℓ (growingMul ħ a b)
        induction hℓ using Submodule.span_induction with
        | mem ℓ h =>
          obtain ⟨x, rfl⟩ := h
          exact contDiff_const.add ((((ofRealCLM.contDiff.mul contDiff_const).cexp).sub
            contDiff_const).mul contDiff_const)
        | zero => exact contDiff_const
        | add ℓ ℓ' _ _ h h' => exact h.add h'
        | smul c ℓ _ h => exact h.const_smul c
      act _ _ := LinearEquiv.refl ℂ _
      act_mul _ _ _ _ _ := rfl
      act_star _ _ _ _ := rfl
      act_one ħ _ := ⟨1, 1, (hone ħ 1).1, (hone ħ 1).1, fun a => by
        rw [(hone ħ a).1, (hone ħ a).2]; rfl⟩
      act_mul_act ħ _ _ _ := ⟨1, 1, (hone ħ 1).1, (hone ħ 1).1, fun a => by
        rw [(hone ħ _).1, (hone ħ _).2]; rfl⟩
      classical :=
        { toFun a := ⟨a, trivial⟩
          invFun a := a.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      classical_mul a b := by
        refine Subtype.ext (funext fun x => ?_)
        change growingMul 0 a b x = a x * b x
        simp [growingMul_apply]
      classical_one := rfl
      classical_star _ := rfl
      classical_act g a x := by rw [h1 g]; rfl
      bracket ℓ a b := by
        simp only [growingMul_comm _ b a, sub_self, smul_zero]
        exact tendsto_const_nhds }
  refine ⟨P, Q, fun x => x.elim 0 1, fun _ => ?_⟩
  let v (k : ℕ) : Submodule.span ℂ ((fun ħ => Q.mul ħ (fun x => x.elim 0 1)
      fun x => x.elim 0 1) '' Set.Icc 0 1) :=
    ⟨_, Submodule.subset_span ⟨1 / ((k : ℝ) + 1), ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩, rfl⟩⟩
  let χ (k : ℕ) : Multiplicative ℕ →* ℂ :=
    (powersHom ℂ (Complex.exp ((1 / ((k : ℝ) + 1) : ℝ))))
  have hχ : Function.Injective χ := fun k k' h => by
    have h := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simp only [χ, powersHom_apply, toAdd_ofAdd, pow_one, ← ofReal_exp] at h
    have h := Real.exp_injective (ofReal_injective h)
    field_simp at h
    exact_mod_cast (add_right_cancel h).symm
  have hv : LinearIndependent ℂ v := by
    refine .of_comp ((LinearMap.funLeft ℂ ℂ fun n : Multiplicative ℕ => some n.toAdd) ∘ₗ
      Submodule.subtype _) ?_
    have e : (LinearMap.funLeft ℂ ℂ (fun n : Multiplicative ℕ => some n.toAdd) ∘ₗ
        Submodule.subtype _) ∘ v = fun k n => χ k n := by
      ext k n
      change growingMul (1 / ((k : ℝ) + 1)) (fun x => x.elim 0 1) (fun x => x.elim 0 1)
        (some n.toAdd) = χ k n
      simp only [growingMul_apply, χ, powersHom_apply, ← Complex.exp_nat_mul]
      simp [mul_comm]
    rw [e]
    exact (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp χ hχ
  have := hv.finite
  exact not_finite ℕ

end ChekhovFockGraphSanity

namespace Given_3db88b38

namespace GivenExample

def target : Prop :=
    ∃ (Γ : CombinatorialMap)
      (ħ : Real)
      (α : CombinatorialMap.Edge Γ)
      (B : Type)
      (inst4 : Ring.{0} B)
      (inst5 : StarRing.{0} B)
      (inst6 : Algebra.{0, 0} Complex B),
      Nontrivial.{0} B ∧
      ∃ (s : CombinatorialMap.GeneratorCalculus.{0} Γ ħ α B),
      ħ ≠ 0 ∧ ∃ β, CombinatorialMap.weilPetersson Γ β α ≠ 0

end GivenExample

namespace GivenExample
namespace Sol

noncomputable section

open CombinatorialMap Complex
open scoped ContDiff

theorem sameCycle_iff (Γ : CombinatorialMap) (x y : Γ.H) :
    Γ.opp.SameCycle x y ↔ x = y ∨ Γ.opp x = y := by
  constructor
  · rintro ⟨i, rfl⟩
    have h2 : Γ.opp ^ (2 : ℤ) = 1 := by
      ext z
      rw [zpow_two]
      exact Γ.opp_opp z
    rcases Int.emod_two_eq_zero_or_one i with h | h
    · left
      have hi : i = 2 * (i / 2) := by omega
      rw [hi, zpow_mul, h2, one_zpow]
      rfl
    · right
      have hi : i = 2 * (i / 2) + 1 := by omega
      rw [hi, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem edge_eq_iff (Γ : CombinatorialMap) (x y : Γ.H) :
    Γ.edge x = Γ.edge y ↔ x = y ∨ Γ.opp x = y :=
  Quotient.eq.trans (sameCycle_iff Γ x y)

theorem edge_surj (Γ : CombinatorialMap) (e : Γ.Edge) : ∃ x, Γ.edge x = e :=
  Quotient.inductionOn e fun x => ⟨x, rfl⟩

/-- The bracket of the edges of two half-edges, as a decidable count. -/
def wpf (Γ : CombinatorialMap) (x y : Γ.H) : ℤ :=
  ((Finset.univ.filter fun h : Γ.H =>
      (h = x ∨ Γ.opp h = x) ∧ (Γ.rot h = y ∨ Γ.opp (Γ.rot h) = y)).card : ℤ) -
    ((Finset.univ.filter fun h : Γ.H =>
      (h = y ∨ Γ.opp h = y) ∧ (Γ.rot h = x ∨ Γ.opp (Γ.rot h) = x)).card : ℤ)

theorem wp_eq (Γ : CombinatorialMap) (x y : Γ.H) :
    Γ.weilPetersson (Γ.edge x) (Γ.edge y) = wpf Γ x y := by
  unfold weilPetersson wpf
  simp only [edge_eq_iff]

def oppFun : Fin 6 → Fin 6 := fun h => h + 3
def rotFun : Fin 6 → Fin 6 := ![1, 2, 0, 3, 4, 5]
def rotInv : Fin 6 → Fin 6 := ![2, 0, 1, 3, 4, 5]

theorem oppFun_oppFun : ∀ h, oppFun (oppFun h) = h := by decide
theorem oppFun_ne : ∀ h, oppFun h ≠ h := by decide
theorem rotInv_rotFun : ∀ h, rotInv (rotFun h) = h := by decide
theorem rotFun_rotInv : ∀ h, rotFun (rotInv h) = h := by decide

abbrev Γ₀ : CombinatorialMap where
  H := Fin 6
  rot := ⟨rotFun, rotInv, rotInv_rotFun, rotFun_rotInv⟩
  opp := ⟨oppFun, oppFun, oppFun_oppFun, oppFun_oppFun⟩
  opp_opp := oppFun_oppFun
  opp_ne := oppFun_ne

theorem wpf_plucker :
    ∀ x y : Fin 6, wpf Γ₀ x y = wpf Γ₀ x 0 * wpf Γ₀ 2 y - wpf Γ₀ 2 x * wpf Γ₀ y 0 := by
  decide

theorem wpf_20 : wpf Γ₀ 2 0 = 1 := by decide
theorem wpf_00 : wpf Γ₀ 0 0 = 0 := by decide

def e0 : Γ₀.Edge := Γ₀.edge 0
def e2 : Γ₀.Edge := Γ₀.edge 2

theorem wp_e2_e0 : Γ₀.weilPetersson e2 e0 = 1 := (wp_eq Γ₀ 2 0).trans wpf_20
theorem wp_e0_e0 : Γ₀.weilPetersson e0 e0 = 0 := (wp_eq Γ₀ 0 0).trans wpf_00

theorem wp_plucker (β γ : Γ₀.Edge) :
    Γ₀.weilPetersson β γ =
      Γ₀.weilPetersson β e0 * Γ₀.weilPetersson e2 γ -
        Γ₀.weilPetersson e2 β * Γ₀.weilPetersson γ e0 := by
  obtain ⟨x, rfl⟩ := edge_surj Γ₀ β
  obtain ⟨y, rfl⟩ := edge_surj Γ₀ γ
  unfold e0 e2
  rw [wp_eq, wp_eq, wp_eq, wp_eq, wp_eq]
  exact wpf_plucker x y

theorem sf_differentiableAt (f : smoothFunctions) (x : ℝ) :
    DifferentiableAt ℝ (f : ℝ → ℂ) x := by
  have hf : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.2
  exact (hf.differentiable (by simp)).differentiableAt

theorem smoothDeriv_mul (f g : smoothFunctions) :
    smoothDeriv (f * g) = smoothDeriv f * g + f * smoothDeriv g := by
  apply Subtype.ext
  funext x
  exact deriv_mul (sf_differentiableAt f x) (sf_differentiableAt g x)

theorem smoothDeriv_add (f g : smoothFunctions) :
    smoothDeriv (f + g) = smoothDeriv f + smoothDeriv g := by
  apply Subtype.ext
  funext x
  exact deriv_add (sf_differentiableAt f x) (sf_differentiableAt g x)

theorem smoothDeriv_smul (c : ℂ) (f : smoothFunctions) :
    smoothDeriv (c • f) = c • smoothDeriv f := by
  apply Subtype.ext
  funext x
  exact deriv_const_smul c (sf_differentiableAt f x)

theorem smoothDeriv_star (f : smoothFunctions) :
    smoothDeriv (star f) = star (smoothDeriv f) := by
  apply Subtype.ext
  funext x
  exact ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
    (sf_differentiableAt f x).hasDerivAt).deriv

/-- The coordinate function. -/
def coord : smoothFunctions :=
  ⟨((↑) : ℝ → ℂ), show ContDiff ℝ ∞ ((↑) : ℝ → ℂ) from ofRealCLM.contDiff⟩

theorem smoothDeriv_coord : smoothDeriv coord = 1 := by
  apply Subtype.ext
  funext x
  have h : HasDerivAt ((↑) : ℝ → ℂ) ((1 : ℝ) : ℂ) x := (hasDerivAt_id x).ofReal_comp
  rw [ofReal_one] at h
  exact h.deriv

theorem star_coord : star coord = coord := by
  apply Subtype.ext
  funext x
  exact conj_ofReal x

/-- The operators on the smooth functions. -/
def Op : Type := Module.End ℂ smoothFunctions

instance : Ring Op := inferInstanceAs (Ring (Module.End ℂ smoothFunctions))

instance : Algebra ℂ Op := inferInstanceAs (Algebra ℂ (Module.End ℂ smoothFunctions))

/-- An operator, applied. -/
def Op.act (a : Op) (g : smoothFunctions) : smoothFunctions :=
  (show smoothFunctions →ₗ[ℂ] smoothFunctions from a) g

theorem Op.ext {a b : Op} (h : ∀ g, a.act g = b.act g) : a = b :=
  LinearMap.ext h

/-- Differentiation. -/
def Dop : Op :=
  show smoothFunctions →ₗ[ℂ] smoothFunctions from
    { toFun := smoothDeriv
      map_add' := smoothDeriv_add
      map_smul' := smoothDeriv_smul }

/-- Multiplication. -/
def Lop : smoothFunctions →ₐ[ℂ] Op := Algebra.lmul ℂ smoothFunctions

theorem Dop_mul_Lop (f : smoothFunctions) :
    Dop * Lop f = Lop f * Dop + Lop (smoothDeriv f) := by
  apply Op.ext
  intro g
  show smoothDeriv (f * g) = f * smoothDeriv g + smoothDeriv f * g
  rw [smoothDeriv_mul, add_comm]

theorem Lop_comm (f g : smoothFunctions) : Lop f * Lop g = Lop g * Lop f := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem Dop_mul_X : Dop * Lop coord = Lop coord * Dop + 1 := by
  rw [Dop_mul_Lop, smoothDeriv_coord, map_one]

instance : Nontrivial Op := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : (0 : Op).act 1 = (1 : Op).act 1 := by rw [h]
  have h2 : ((0 : smoothFunctions) : ℝ → ℂ) 0 = ((1 : smoothFunctions) : ℝ → ℂ) 0 :=
    congrFun (congrArg Subtype.val h1) 0
  exact zero_ne_one h2

section Double

variable (A : Type) [Ring A] [Algebra ℂ A]

/-- The double `A × Aᵐᵒᵖ` of a `ℂ`-algebra; it has a `∗`, the swap. -/
def Dbl : Type := A × Aᵐᵒᵖ

instance : Ring (Dbl A) := inferInstanceAs (Ring (A × Aᵐᵒᵖ))

instance : StarRing (Dbl A) where
  star p := (p.2.unop, MulOpposite.op p.1)
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

/-- The scalars of the double: conjugated in the second factor. -/
def dblScalar : ℂ →+* Dbl A :=
  RingHom.prod (algebraMap ℂ A) ((algebraMap ℂ Aᵐᵒᵖ).comp (starRingEnd ℂ))

theorem dblScalar_comm (c : ℂ) (p : Dbl A) : dblScalar A c * p = p * dblScalar A c :=
  Prod.ext (Algebra.commutes c p.1) (Algebra.commutes (starRingEnd ℂ c) p.2)

instance : Algebra ℂ (Dbl A) := (dblScalar A).toAlgebra' (dblScalar_comm A)

variable {A}

/-- The first projection. -/
def dblFst : Dbl A →+* A := RingHom.fst A Aᵐᵒᵖ

/-- The second projection. -/
def dblSnd : Dbl A →+* Aᵐᵒᵖ := RingHom.snd A Aᵐᵒᵖ

omit [Algebra ℂ A] in
theorem dbl_ext {p q : Dbl A} (h1 : dblFst p = dblFst q) (h2 : dblSnd p = dblSnd q) : p = q :=
  Prod.ext h1 h2

theorem dblFst_smul (c : ℂ) (p : Dbl A) : dblFst (c • p) = c • dblFst p :=
  (Algebra.smul_def c p.1).symm

theorem dblSnd_smul (c : ℂ) (p : Dbl A) : dblSnd (c • p) = starRingEnd ℂ c • dblSnd p :=
  (Algebra.smul_def (starRingEnd ℂ c) p.2).symm

/-- An algebra map into `A` from a `∗`-algebra gives a `∗`-map into the double. -/
def dblHom {R : Type} [Semiring R] [StarRing R] [Algebra ℂ R] (ρ : R →ₐ[ℂ] A)
    (hR : ∀ c : ℂ, star (algebraMap ℂ R c) = algebraMap ℂ R (starRingEnd ℂ c)) :
    R →⋆ₐ[ℂ] Dbl A where
  toFun r := (ρ r, MulOpposite.op (ρ (star r)))
  map_one' := by
    rw [star_one, map_one]
    rfl
  map_mul' r s := by
    rw [star_mul, map_mul, map_mul]
    rfl
  map_zero' := by
    rw [star_zero, map_zero]
    rfl
  map_add' r s := by
    rw [star_add, map_add, map_add]
    rfl
  commutes' c := by
    rw [hR, AlgHom.commutes, AlgHom.commutes]
    rfl
  map_star' r := by
    show (ρ (star r), MulOpposite.op (ρ (star (star r)))) =
      (ρ (star r), MulOpposite.op (ρ r))
    rw [star_star]

theorem dblFst_hom {R : Type} [Semiring R] [StarRing R] [Algebra ℂ R] (ρ : R →ₐ[ℂ] A)
    (hR : ∀ c : ℂ, star (algebraMap ℂ R c) = algebraMap ℂ R (starRingEnd ℂ c)) (r : R) :
    dblFst (dblHom ρ hR r) = ρ r :=
  rfl

theorem dblSnd_hom {R : Type} [Semiring R] [StarRing R] [Algebra ℂ R] (ρ : R →ₐ[ℂ] A)
    (hR : ∀ c : ℂ, star (algebraMap ℂ R c) = algebraMap ℂ R (starRingEnd ℂ c)) (r : R) :
    dblSnd (dblHom ρ hR r) = MulOpposite.op (ρ (star r)) :=
  rfl

omit [Algebra ℂ A] in
theorem dbl_nontrivial [Nontrivial A] : Nontrivial (Dbl A) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg Prod.fst h)⟩⟩

end Double

theorem star_gen (Γ : CombinatorialMap) (ħ : ℝ) (α : Γ.Edge) :
    star (Γ.chekhovFockGen ħ α) = Γ.chekhovFockGen ħ α := by
  let : Algebra ℂ (Γ.ChekhovFockAlgebra ħ)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have hg : ChekhovFockAlgebra.starRingHom Γ ħ (Γ.chekhovFockGen ħ α) =
      MulOpposite.op (Γ.chekhovFockGen ħ α) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  show (ChekhovFockAlgebra.starRingHom Γ ħ (Γ.chekhovFockGen ħ α)).unop = _
  rw [hg, MulOpposite.unop_op]

theorem star_algebraMap_cf (Γ : CombinatorialMap) (ħ : ℝ) (c : ℂ) :
    star (algebraMap ℂ (Γ.ChekhovFockAlgebra ħ) c) =
      algebraMap ℂ (Γ.ChekhovFockAlgebra ħ) (starRingEnd ℂ c) := by
  let : Algebra ℂ (Γ.ChekhovFockAlgebra ħ)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have hs : ChekhovFockAlgebra.starRingHom Γ ħ (algebraMap ℂ _ c) =
      MulOpposite.op (algebraMap ℂ _ (starRingEnd ℂ c)) := by
    rw [← (RingQuot.mkAlgHom ℂ (Γ.ChekhovFockRel ħ)).commutes c]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (AlgHom.commutes _ c)
  show (ChekhovFockAlgebra.starRingHom Γ ħ (algebraMap ℂ _ c)).unop = _
  rw [hs, MulOpposite.unop_op]

theorem comm_lin (a b a' b' : ℂ) :
    (a • Lop coord + b • Dop) * (a' • Lop coord + b' • Dop) =
      (a' • Lop coord + b' • Dop) * (a • Lop coord + b • Dop) +
        algebraMap ℂ Op (b * a' - a * b') := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Dop_mul_X, smul_add,
    Algebra.algebraMap_eq_smul_one]
  module

/-- `2πħ i`. -/
def kap (ħ : ℝ) : ℂ := ((2 * Real.pi * ħ : ℝ) : ℂ) * I

theorem kap_mul (ħ : ℝ) (n : ℤ) :
    (n : ℂ) * kap ħ = ((2 * Real.pi * ħ * n : ℝ) : ℂ) * I := by
  unfold kap
  push_cast
  ring

/-- The operator of the edge `β`. -/
def Zop (ħ : ℝ) (β : Γ₀.Edge) : Op :=
  (Γ₀.weilPetersson e2 β : ℂ) • Lop coord + ((Γ₀.weilPetersson β e0 : ℂ) * kap ħ) • Dop

theorem Zop_e0 (ħ : ℝ) : Zop ħ e0 = Lop coord := by
  unfold Zop
  rw [wp_e2_e0, wp_e0_e0]
  simp

theorem Zop_rel (ħ : ℝ) (β γ : Γ₀.Edge) :
    Zop ħ β * Zop ħ γ = Zop ħ γ * Zop ħ β +
      algebraMap ℂ Op (((2 * Real.pi * ħ * Γ₀.weilPetersson β γ : ℝ) : ℂ) * I) := by
  unfold Zop
  rw [comm_lin, ← kap_mul, wp_plucker β γ]
  congr 2
  push_cast
  ring

theorem Zop_comm (ħ : ℝ) (β : Γ₀.Edge) (f : smoothFunctions) :
    Zop ħ β * Lop f - Lop f * Zop ħ β =
      (((2 * Real.pi * ħ * Γ₀.weilPetersson β e0 : ℝ) : ℂ) * I) • Lop (smoothDeriv f) := by
  unfold Zop
  rw [← kap_mul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    Lop_comm coord f, Dop_mul_Lop, smul_add]
  abel

/-- The representation. -/
def cfHom (ħ : ℝ) : Γ₀.ChekhovFockAlgebra ħ →ₐ[ℂ] Op :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Zop ħ), by
    rintro _ _ ⟨β, γ, rfl, rfl⟩
    rw [map_mul, map_add, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      AlgHom.commutes]
    exact Zop_rel ħ β γ⟩

theorem cfHom_gen (ħ : ℝ) (β : Γ₀.Edge) : cfHom ħ (Γ₀.chekhovFockGen ħ β) = Zop ħ β :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem star_algebraMap_sf (c : ℂ) :
    star (algebraMap ℂ smoothFunctions c) = algebraMap ℂ smoothFunctions (starRingEnd ℂ c) :=
  (algebraMap_star_comm c).symm

theorem conj_scalar (r : ℝ) : starRingEnd ℂ ((r : ℂ) * I) = -((r : ℂ) * I) := by
  rw [map_mul, conj_ofReal, conj_I, mul_neg]

/-- The calculus. -/
def genCalc (ħ : ℝ) : Γ₀.GeneratorCalculus ħ e0 (Dbl Op) where
  toStarAlgHom := dblHom (A := Op) (cfHom ħ) (star_algebraMap_cf Γ₀ ħ)
  eval := dblHom (A := Op) Lop star_algebraMap_sf
  eval_coord := by
    show dblHom (A := Op) Lop star_algebraMap_sf coord =
      dblHom (A := Op) (cfHom ħ) (star_algebraMap_cf Γ₀ ħ) (Γ₀.chekhovFockGen ħ e0)
    apply dbl_ext
    · rw [dblFst_hom, dblFst_hom, cfHom_gen, Zop_e0]
    · rw [dblSnd_hom, dblSnd_hom, star_coord, star_gen, cfHom_gen, Zop_e0]
  eval_comm β f := by
    apply dbl_ext
    · rw [map_sub, map_mul, map_mul, dblFst_smul, dblFst_hom, dblFst_hom, dblFst_hom, cfHom_gen]
      exact Zop_comm ħ β f
    · rw [map_sub, map_mul, map_mul, dblSnd_smul, dblSnd_hom, dblSnd_hom, dblSnd_hom, star_gen,
        cfHom_gen, conj_scalar, ← smoothDeriv_star]
      show MulOpposite.op (Lop (star f) * Zop ħ β - Zop ħ β * Lop (star f)) =
        MulOpposite.op (-(((2 * Real.pi * ħ * Γ₀.weilPetersson β e0 : ℝ) : ℂ) * I) •
          Lop (smoothDeriv (star f)))
      rw [← neg_sub, Zop_comm, neg_smul]

end

end Sol

theorem solution : target :=
  ⟨Sol.Γ₀, 1, Sol.e0, Sol.Dbl Sol.Op, inferInstance, inferInstance, inferInstance,
    Sol.dbl_nontrivial, Sol.genCalc 1, one_ne_zero, Sol.e2, by
      rw [Sol.wp_e2_e0]
      exact one_ne_zero⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for `GeneratorCalculus`, read off its
proof term and written out. -/
noncomputable def example_GeneratorCalculus :=
  GivenExample.Sol.genCalc 1

end Given_3db88b38

