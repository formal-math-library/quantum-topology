import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.Lemmas.Hopf.AdLocallyFinite
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.Lemmas.QuantumGroup.AdjointAction

/-!
# Tests for the coadjoint action of a Hopf algebra on its dual

The coadjoint action `HopfAlgebra.dualAdjointAction` is compared with the adjoint action
`Hopf.adjoint`, shown to be a right action, and computed on group algebras.
-/

namespace HopfAlgebra.BraidedDualSanity

open Coalgebra TensorProduct

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

/-- The adjoint action of this library agrees with `Hopf.adjoint`: both are
`h ▷ x = ∑ h₁ * x * S h₂`. -/
theorem adjointAction_eq_adjoint (h x : H) :
    adjointAction (k := k) h x = Hopf.adjoint k h x := by
  have key : ∀ z : H ⊗[k] H,
      sandwich ((antipode k : H →ₗ[k] H).lTensor H z) x = Hopf.adjointAux k x z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [sandwich]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  rw [Hopf.adjoint_apply, ← key]
  rfl

/-- The coadjoint action evaluates a functional on the adjoint action:
`Ad(h)(f)(x) = f(h ▷ x)`. -/
theorem dualAdjointAction_apply (h : H) (f : Module.Dual k H) (x : H) :
    dualAdjointAction h f x = f (Hopf.adjoint k h x) := by
  rw [← adjointAction_eq_adjoint]
  rfl

/-- The printed formula, with the coproduct written as a finite sum `Δ h = ∑ h₁ ⊗ h₂`:
`Ad(h)(f)(x) = ∑ f(h₁ x S(h₂))`. -/
theorem dualAdjointAction_eq_sum (h : H) (f : Module.Dual k H) (x : H) :
    dualAdjointAction h f x =
      ∑ i ∈ (ℛ k h).index, f ((ℛ k h).left i * x * antipode k ((ℛ k h).right i)) := by
  rw [dualAdjointAction_apply, Hopf.adjoint_eq_sum, map_sum]

/-- `Ad(1) = id`. -/
theorem dualAdjointAction_one : dualAdjointAction (k := k) (1 : H) = LinearMap.id := by
  ext f x
  rw [dualAdjointAction_apply, Hopf.adjoint_one_left]
  rfl

/-- `Ad(gh) = Ad(h) ∘ Ad(g)`: the coadjoint action is a right action of `H` on its dual. -/
theorem dualAdjointAction_mul (g h : H) :
    dualAdjointAction (k := k) (g * h) = dualAdjointAction h ∘ₗ dualAdjointAction g := by
  ext f x
  rw [LinearMap.comp_apply, dualAdjointAction_apply, dualAdjointAction_apply,
    dualAdjointAction_apply, Hopf.adjoint_mul_left]

/-- A group-like element `g` acts by `Ad(g)(f)(x) = f(g x S(g))`. -/
theorem dualAdjointAction_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g)
    (f : Module.Dual k H) (x : H) : dualAdjointAction g f x = f (g * x * antipode k g) := by
  rw [dualAdjointAction_apply, Hopf.adjoint_of_isGroupLikeElem hg]

/-- The counit is an invariant functional: `Ad(h)(ε) = ε(h) ε`. -/
theorem dualAdjointAction_counit (h : H) :
    dualAdjointAction h (counit : H →ₗ[k] k) = (counit h : k) • (counit : H →ₗ[k] k) := by
  ext x
  rw [dualAdjointAction_apply, Hopf.isAdInvariant_counit h x]
  rfl

/-- On a commutative Hopf algebra the coadjoint action is trivial: `Ad(h)(f) = ε(h) f`. -/
theorem dualAdjointAction_of_comm {A : Type*} [CommRing A] [HopfAlgebra k A] (h : A)
    (f : Module.Dual k A) : dualAdjointAction h f = (counit h : k) • f := by
  ext x
  rw [dualAdjointAction_apply, Hopf.adjoint_of_commutative, map_smul]
  rfl

/-- On a group algebra a group element acts on functionals through conjugation of the argument:
`Ad(g)(f)(x) = f(g x g⁻¹)`. -/
theorem dualAdjointAction_of_of {G : Type*} [Group G] (g x : G)
    (f : Module.Dual k (MonoidAlgebra k G)) :
    dualAdjointAction (MonoidAlgebra.of k G g) f (MonoidAlgebra.of k G x) =
      f (MonoidAlgebra.of k G (g * x * g⁻¹)) := by
  rw [dualAdjointAction_apply, Hopf.adjoint_of_of]

/-- In the group algebra of the symmetric group on three letters, for the three-cycle
`c = (0 1)(1 2)` and `f` the coefficient of `(1 2)`: `Ad(c)(f)((0 1)) = f(c (0 1) c⁻¹) = 1`,
because `c (0 1) c⁻¹ = (1 2)`. -/
theorem dualAdjointAction_perm :
    dualAdjointAction (k := ℚ)
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1 * Equiv.swap 1 2))
      (Finsupp.lapply (Equiv.swap 1 2) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) = 1 := by
  rw [dualAdjointAction_of_of,
    show (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ :
      Equiv.Perm (Fin 3)) = Equiv.swap 1 2 by decide]
  simp [MonoidAlgebra.of_apply]

/-- The action is not trivial: with the same `c` and `f`, `Ad(c)(f)((1 2)) = 0` although
`f((1 2)) = 1`, because `c (1 2) c⁻¹ = (0 2)`. -/
theorem dualAdjointAction_perm_ne :
    dualAdjointAction (k := ℚ)
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1 * Equiv.swap 1 2))
      (Finsupp.lapply (Equiv.swap 1 2) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2)) = 0 := by
  rw [dualAdjointAction_of_of,
    show (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ :
      Equiv.Perm (Fin 3)) = Equiv.swap 0 2 by decide]
  simp only [MonoidAlgebra.of_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply]
  rw [Finsupp.single_apply, if_neg (by decide)]

end HopfAlgebra.BraidedDualSanity

/-!
# Tests for the ad-locally finite part

`HopfAlgebra.adLocallyFinitePart`:

* membership says that the orbit under the adjoint action is finite-dimensional
  (`mem_iff_finite_range`); for the quantum group `U_q(𝔤)` this is the orbit `{x ▷ y}` under
  `x ▷ y = ∑ x₁ y S(x₂)` (`mem_uq_iff`), and the generators act by the usual formulas
  (`adjointAction_E`, `adjointAction_F`, `adjointAction_K`);
* the part is stable under the adjoint action and closed under products: it is a subalgebra
  (`adjointAction_mem`, `mul_mem`, `exists_subalgebra`); central elements lie in it;
* the part is everything for finite-dimensional and for commutative Hopf algebras;
* in a group algebra a group element is ad-locally finite exactly when it has finitely many
  conjugates, so the part is proper for the permutations of `ℕ`;
* in `U_q(𝔰𝔩₂)` the elements `K_α`, `E` and `F K_α` are ad-locally finite
  (`K_root_mem`, `E_mem`, `F_mul_K_root_mem`), while for `q` not a root of unity the inverse
  powers `K_α⁻ᵐ`, `m ≥ 1`, and `F` are not (`K_neg_nsmul_root_notMem`, `F_notMem`): the part is a
  proper subalgebra that the antipode does not preserve;
* in `U_q(𝔤)` of any rank, for `q` not a root of unity, `K_i⁻ᵐ` is not ad-locally finite as soon
  as no power of `E_i` vanishes (`K_neg_nsmul_root_notMem_of_E_pow_ne_zero`).

The coadjoint action of `E_i` in `U_q(𝔤)` is written out in `dualAdjointAction_E`.
-/

namespace HopfAlgebra.AdLocallyFiniteSanity

open Coalgebra TensorProduct HopfAlgebra.BraidedDualSanity

section General

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

/-- The printed form of the condition: `x` lies in the ad-locally finite part exactly when its
orbit `H ▷ x = {h ▷ x}` under the adjoint action, which is a subspace, is finite-dimensional. -/
theorem mem_iff_finite_range (x : H) :
    x ∈ adLocallyFinitePart k H ↔
      Module.Finite k (LinearMap.range ((adjointAction (k := k) (H := H)).flip x)) := by
  constructor
  · rintro ⟨W, hW, hx, hWs⟩
    have hle : LinearMap.range ((adjointAction (k := k) (H := H)).flip x) ≤ W := by
      rintro _ ⟨h, rfl⟩
      exact hWs h x hx
    exact Submodule.finiteDimensional_of_le hle
  · intro hfin
    refine ⟨LinearMap.range ((adjointAction (k := k) (H := H)).flip x), hfin, ⟨1, ?_⟩, ?_⟩
    · change adjointAction (k := k) 1 x = x
      rw [adjointAction_eq_adjoint, Hopf.adjoint_one_left]
    · rintro h _ ⟨g, rfl⟩
      refine ⟨h * g, ?_⟩
      change adjointAction (k := k) (h * g) x =
        adjointAction (k := k) h (adjointAction (k := k) g x)
      rw [adjointAction_eq_adjoint, adjointAction_eq_adjoint, adjointAction_eq_adjoint,
        Hopf.adjoint_mul_left]

/-- A central element lies in the ad-locally finite part: its orbit is the line through it. -/
theorem mem_of_central {z : H} (hz : ∀ x : H, x * z = z * x) : z ∈ adLocallyFinitePart k H := by
  refine ⟨Submodule.span k {z}, inferInstance, Submodule.mem_span_singleton_self z, ?_⟩
  intro h w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul, adjointAction_eq_adjoint,
    (Hopf.adjoint_eq_counit_smul_iff_central (R := k) z).2 hz h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))

/-- The unit lies in the ad-locally finite part. -/
theorem one_mem : (1 : H) ∈ adLocallyFinitePart k H :=
  mem_of_central fun x => by rw [mul_one, one_mul]

/-- For a finite-dimensional Hopf algebra every element is ad-locally finite. -/
theorem eq_top_of_finite [Module.Finite k H] : adLocallyFinitePart k H = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

/-- For a commutative Hopf algebra every element is ad-locally finite: the adjoint action is
trivial. -/
theorem eq_top_of_comm {A : Type*} [CommRing A] [HopfAlgebra k A] : adLocallyFinitePart k A = ⊤ :=
  eq_top_iff.2 fun x _ => mem_of_central fun y => mul_comm y x

/-- The ad-locally finite part is stable under the adjoint action. -/
theorem adjointAction_mem {x : H} (hx : x ∈ adLocallyFinitePart k H) (h : H) :
    adjointAction (k := k) h x ∈ adLocallyFinitePart k H := by
  obtain ⟨W, hW, hxW, hWs⟩ := hx
  exact ⟨W, hW, hWs h x hxW, hWs⟩

/-- The ad-locally finite part is closed under products: if `x` lies in the stable subspace `W`
and `y` in `W'`, both finite-dimensional, then `x * y` lies in the span `W * W'` of the products,
which is finite-dimensional and stable because `h ▷ (a * b) = ∑ (h₁ ▷ a) * (h₂ ▷ b)`. -/
theorem mul_mem {x y : H} (hx : x ∈ adLocallyFinitePart k H)
    (hy : y ∈ adLocallyFinitePart k H) : x * y ∈ adLocallyFinitePart k H := by
  obtain ⟨W, hW, hxW, hWs⟩ := hx
  obtain ⟨W', hW', hyW', hW's⟩ := hy
  refine ⟨W * W', ?_, Submodule.mul_mem_mul hxW hyW', fun h w hw => ?_⟩
  · exact Module.Finite.iff_fg.2
      (Submodule.FG.mul (Module.Finite.iff_fg.1 hW) (Module.Finite.iff_fg.1 hW'))
  · refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [adjointAction_eq_adjoint, Hopf.adjoint_mul_right]
      refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ ?_
      · rw [← adjointAction_eq_adjoint]
        exact hWs _ a ha
      · rw [← adjointAction_eq_adjoint]
        exact hW's _ b hb
    · rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- The ad-locally finite part is a subalgebra: some subalgebra has the same elements. -/
theorem exists_subalgebra :
    ∃ S : Subalgebra k H, Subalgebra.toSubmodule S = adLocallyFinitePart k H :=
  ⟨(adLocallyFinitePart k H).toSubalgebra one_mem fun _ _ => mul_mem,
    Submodule.toSubalgebra_toSubmodule _ _ _⟩

end General

section GroupAlgebra

variable {k : Type*} [Field k] {G : Type*} [Group G]

/-- In a group algebra a group element acts on a group element by conjugation. -/
theorem adjointAction_of_of (c g : G) :
    adjointAction (k := k) (MonoidAlgebra.of k G c) (MonoidAlgebra.of k G g) =
      MonoidAlgebra.of k G (c * g * c⁻¹) := by
  rw [adjointAction_eq_adjoint, Hopf.adjoint_of_of]

/-- In a group algebra, a group element with finitely many conjugates is ad-locally finite: the
span of its conjugates is finite-dimensional and stable. -/
theorem of_mem_of_finite_conjugates (g : G) (hg : (Set.range fun c : G => c * g * c⁻¹).Finite) :
    MonoidAlgebra.of k G g ∈ adLocallyFinitePart k (MonoidAlgebra k G) := by
  refine ⟨Submodule.span k (MonoidAlgebra.of k G '' Set.range fun c : G => c * g * c⁻¹),
    Module.Finite.span_of_finite k (hg.image _),
    Submodule.subset_span ⟨g, ⟨1, by simp⟩, rfl⟩, ?_⟩
  intro h w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
    induction h using MonoidAlgebra.induction_on with
    | of d =>
      rw [adjointAction_of_of]
      exact Submodule.subset_span ⟨_, ⟨d * c, by simp [mul_assoc]⟩, rfl⟩
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hx hy
    | smul r x hx =>
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- In a group algebra, a group element with infinitely many conjugates is not ad-locally
finite: a stable subspace containing it contains the linearly independent family of its
conjugates. -/
theorem of_notMem_of_infinite_conjugates (g : G)
    (hg : (Set.range fun c : G => c * g * c⁻¹).Infinite) :
    MonoidAlgebra.of k G g ∉ adLocallyFinitePart k (MonoidAlgebra k G) := by
  rintro ⟨W, hW, hgW, hWs⟩
  have hmem : ∀ x : Set.range fun c : G => c * g * c⁻¹, MonoidAlgebra.of k G x.1 ∈ W := by
    rintro ⟨_, c, rfl⟩
    rw [← adjointAction_of_of]
    exact hWs _ _ hgW
  have hli : LinearIndependent k fun x : Set.range fun c : G => c * g * c⁻¹ =>
      (⟨MonoidAlgebra.of k G x.1, hmem x⟩ : W) := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact (MonoidAlgebra.basis G k).linearIndependent.comp Subtype.val Subtype.val_injective
  exact hg (Set.finite_coe_iff.1 hli.finite_of_isNoetherian)

/-- A transposition of the natural numbers has infinitely many conjugates, so it is not
ad-locally finite in the group algebra of the permutations of `ℕ`: the ad-locally finite part is
a proper subspace there. -/
theorem of_swap_notMem :
    MonoidAlgebra.of ℚ (Equiv.Perm ℕ) (Equiv.swap 0 1) ∉
      adLocallyFinitePart ℚ (MonoidAlgebra ℚ (Equiv.Perm ℕ)) := by
  refine of_notMem_of_infinite_conjugates _ ?_
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Equiv.swap 0 (n + 2))
    (fun m n h => ?_) fun n => ⟨Equiv.swap 1 (n + 2), ?_⟩
  · have := congrArg (fun σ : Equiv.Perm ℕ => σ 0) h
    simpa using this
  · change Equiv.swap 1 (n + 2) * Equiv.swap 0 1 * (Equiv.swap 1 (n + 2))⁻¹ = _
    rw [← Equiv.swap_apply_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

end GroupAlgebra

section QuantumGroup

open QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {C : CartanDatum I}

section Lattice

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}

/-- The source's notion: an element `y` of the quantum group `U_q(𝔤)` is ad-locally finite
exactly when its orbit `{x ▷ y}` under the adjoint action `x ▷ y = ∑ x₁ y S(x₂)`, which is the
range of the linear map `x ↦ x ▷ y`, is finite-dimensional. -/
theorem mem_uq_iff (y : Uq k q R) :
    y ∈ adLocallyFinitePart k (Uq k q R) ↔
      Module.Finite k (LinearMap.range ((Hopf.adjoint k).flip y)) := by
  have h : adjointAction (k := k) (H := Uq k q R) = Hopf.adjoint k :=
    LinearMap.ext fun a => LinearMap.ext fun b => adjointAction_eq_adjoint a b
  rw [mem_iff_finite_range, h]

/-- In `U_q(𝔤)` the generator `E_i` acts by `E_i ▷ y = (E_i y - y E_i) K_i⁻¹`. -/
theorem adjointAction_E (i : I) (y : Uq k q R) :
    adjointAction (k := k) (Uq.E k q R i) y =
      (Uq.E k q R i * y - y * Uq.E k q R i) * Uq.K k q R (-R.root i) := by
  rw [adjointAction_eq_adjoint, Uq.adjoint_E]

/-- In `U_q(𝔤)` the generator `F_i` acts by `F_i ▷ y = F_i y - K_i⁻¹ y K_i F_i`. -/
theorem adjointAction_F (i : I) (y : Uq k q R) :
    adjointAction (k := k) (Uq.F k q R i) y =
      Uq.F k q R i * y - Uq.K k q R (-R.root i) * y * (Uq.K k q R (R.root i) * Uq.F k q R i) := by
  rw [adjointAction_eq_adjoint, Uq.adjoint_F]

/-- In `U_q(𝔤)` the generator `K_μ` acts by conjugation, `K_μ ▷ y = K_μ y K_μ⁻¹`. -/
theorem adjointAction_K (μ : Λ) (y : Uq k q R) :
    adjointAction (k := k) (Uq.K k q R μ) y = Uq.K k q R μ * y * Uq.K k q R (-μ) := by
  rw [adjointAction_eq_adjoint, Uq.adjoint_K]

/-- In `U_q(𝔤)` of any rank, for `q` not a root of unity and an index `i` such that no power of
`E_i` vanishes, the inverse powers `K_i⁻ᵐ = K_(-mα_i)`, `m ≥ 1`, are not ad-locally finite: a
stable subspace containing `K_(-mα_i)` contains the string `E_i ^ n K_(-(n + m)α_i)`, because
`E_i ▷ (E_i ^ n K_(-(n + m)α_i)) = (1 - q_i ^ (-2 (n + m))) E_i ^ (n + 1) K_(-(n + 1 + m)α_i)`,
and the string is linearly independent. -/
theorem K_neg_nsmul_root_notMem_of_E_pow_ne_zero (R : LatticeDatum C Λ) (i : I)
    (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (hE : ∀ n : ℕ, Uq.E k q R i ^ n ≠ 0) {m : ℕ}
    (hm : m ≠ 0) :
    Uq.K k q R (-(m • R.root i)) ∉ adLocallyFinitePart k (Uq k q R) := by
  rintro ⟨W, hW, hxW, hWs⟩
  have hmem : ∀ n : ℕ, Uq.E k q R i ^ n * Uq.K k q R (-((n + m) • R.root i)) ∈ W := by
    intro n
    induction n with
    | zero => simpa using hxW
    | succ n ih =>
      have h1 := hWs (Uq.E k q R i) _ ih
      rw [adjointAction_eq_adjoint, Uq.adjoint_E_pow_mul_K] at h1
      have hc : (1 : k) - ((q ^ R.pairing i (-((n + m) • R.root i)) : kˣ) : k) ≠ 0 := by
        intro h0
        have h2 := hq _ (Units.ext (sub_eq_zero.mp h0).symm)
        rw [map_neg, map_nsmul, Uq.pairing_root_self, neg_eq_zero, nsmul_eq_mul] at h2
        have hd := C.d_pos i
        have h3 : ((n + m : ℕ) : ℤ) = 0 ∨ (2 * (C.d i : ℤ)) = 0 := mul_eq_zero.mp h2
        omega
      have h2 := (W.smul_mem_iff hc).1 h1
      have h3 : -((n + 1 + m) • R.root i) = -((n + m) • R.root i) - R.root i := by
        rw [show n + 1 + m = n + m + 1 by omega, succ_nsmul, neg_add, sub_eq_add_neg]
      rw [h3]
      exact h2
  have hli : LinearIndependent k fun n : ℕ => (⟨_, hmem n⟩ : W) :=
    LinearIndependent.of_comp W.subtype (Uq.linearIndependent_E_pow_mul_K R i hE _)
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

/-- The coadjoint action in the non-cocommutative Hopf algebra `U_q(𝔤)`: with
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `S(E_i) = -E_i K_i⁻¹`,
`Ad(E_i)(f)(x) = f((E_i x - x E_i) K_i⁻¹)`. -/
theorem dualAdjointAction_E (i : I) (f : Module.Dual k (Uq k q R)) (x : Uq k q R) :
    dualAdjointAction (Uq.E k q R i) f x =
      f ((Uq.E k q R i * x - x * Uq.E k q R i) * Uq.K k q R (-R.root i)) := by
  rw [dualAdjointAction_apply, Uq.adjoint_E]

variable [Unique I]

/-- In rank one, the span of `K_α`, `E`, `F K_α` and `F E - q_i⁻² E F` consists of ad-locally
finite elements: it is stable under the adjoint action and has dimension at most four. -/
theorem adjointSubmodule_le (R : LatticeDatum C Λ) :
    Uq.adjointSubmodule k q R default ≤ adLocallyFinitePart k (Uq k q R) := by
  intro w hw
  refine ⟨Uq.adjointSubmodule k q R default, Module.Finite.span_of_finite k (Set.toFinite _), hw,
    fun h w hw => ?_⟩
  rw [adjointAction_eq_adjoint]
  exact Uq.adjoint_mem_adjointSubmodule h hw

/-- In `U_q(𝔰𝔩₂)` the element `K_α` is ad-locally finite. -/
theorem K_root_mem (R : LatticeDatum C Λ) :
    Uq.K k q R (R.root default) ∈ adLocallyFinitePart k (Uq k q R) :=
  adjointSubmodule_le R (Submodule.subset_span (by simp))

/-- In `U_q(𝔰𝔩₂)` the element `E` is ad-locally finite. -/
theorem E_mem (R : LatticeDatum C Λ) :
    Uq.E k q R default ∈ adLocallyFinitePart k (Uq k q R) :=
  adjointSubmodule_le R (Submodule.subset_span (by simp))

/-- In `U_q(𝔰𝔩₂)` the element `F K_α` is ad-locally finite. -/
theorem F_mul_K_root_mem (R : LatticeDatum C Λ) :
    Uq.F k q R default * Uq.K k q R (R.root default) ∈ adLocallyFinitePart k (Uq k q R) :=
  adjointSubmodule_le R (Submodule.subset_span (by simp))

end Lattice

variable [Unique I]

/-- In `U_q(𝔰𝔩₂)` on the root lattice, for `q` not a root of unity, the inverse powers
`K_α⁻ᵐ = K_(-mα)`, `m ≥ 1`, are not ad-locally finite: no power of `E` vanishes there. -/
theorem K_neg_nsmul_root_notMem (C : CartanDatum I) (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) {m : ℕ}
    (hm : m ≠ 0) :
    Uq.K k q (RootDatum.rootLattice C) (-(m • (RootDatum.rootLattice C).root default)) ∉
      adLocallyFinitePart k (Uq k q (RootDatum.rootLattice C)) :=
  K_neg_nsmul_root_notMem_of_E_pow_ne_zero _ default hq
    (Uq.E_pow_ne_zero_of_generic C hq default) hm

/-- In `U_q(𝔰𝔩₂)` on the root lattice, for `q` not a root of unity, `F` is not ad-locally
finite, because `E ▷ F = (q_i - q_i⁻¹)⁻¹ (1 - K_α⁻²)` is not. With `F K_α` ad-locally finite,
this shows that the part is a proper subalgebra. -/
theorem F_notMem (C : CartanDatum I) (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    Uq.F k q (RootDatum.rootLattice C) default ∉
      adLocallyFinitePart k (Uq k q (RootDatum.rootLattice C)) := by
  intro hF
  have h1 := adjointAction_mem hF (Uq.E k q (RootDatum.rootLattice C) default)
  have hc : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0 :=
    val_sub_val_inv_ne_zero _ (pow_zpow_eq_one q hq (C.d_pos default).ne')
  have h2 : adjointAction (k := k) (Uq.E k q (RootDatum.rootLattice C) default)
      (Uq.F k q (RootDatum.rootLattice C) default) =
      (((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k))⁻¹ •
        (1 - Uq.K k q (RootDatum.rootLattice C)
          (-(2 • (RootDatum.rootLattice C).root default))) := by
    rw [adjointAction_E, Uq.E_mul_F_sub, smul_mul_assoc, sub_mul, Uq.K_mul_K_neg, Uq.K_mul_K,
      two_nsmul, neg_add]
  rw [h2] at h1
  have h3 := (Submodule.smul_mem_iff _ (inv_ne_zero hc)).1 h1
  refine K_neg_nsmul_root_notMem C hq two_ne_zero ?_
  have h4 := Submodule.sub_mem _ (one_mem (k := k)) h3
  rwa [sub_sub_cancel] at h4

/-- In `U_q(𝔰𝔩₂)` on the root lattice, for `q` not a root of unity, the antipode does not
preserve the ad-locally finite part: `K_α` lies in it and `S(K_α) = K_α⁻¹` does not. -/
theorem antipode_K_root_notMem (C : CartanDatum I) (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    HopfAlgebra.antipode k
      (Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default)) ∉
      adLocallyFinitePart k (Uq k q (RootDatum.rootLattice C)) := by
  rw [Uq.hopfAntipode_K]
  have h := K_neg_nsmul_root_notMem (k := k) C hq one_ne_zero
  rwa [one_nsmul] at h

end QuantumGroup

end HopfAlgebra.AdLocallyFiniteSanity

/-!
# Tests for the quantum differential operators

`HopfAlgebra.quantumDifferentialOperators`, the part `D_q = U' ⋉ H°` of the Heisenberg double:

* the product of the double is `(f ⊗ u)(f' ⊗ u') = ∑ f (u₁ ▷ f') ⊗ u₂ u'`
  (`heisenbergDoubleMul_tmul`), `D_q` contains its unit and is closed under it
  (`one_mem`, `mul_mem`): it is an algebra;
* for a finite-dimensional Hopf algebra it is the whole Heisenberg double (`eq_top_of_finite`);
* the first factor is the restricted dual: on `k[ℤ]` the coefficient of the unit, which is no matrix
  coefficient of a finite-dimensional module, does not occur (`coeffOne_tmul_one_notMem`);
* the second factor is the ad-locally finite part: for `U_q(𝔰𝔩₂)` the generator `E` occurs and `F`
  does not (`one_tmul_E_mem`, `one_tmul_F_notMem`).
-/

namespace HopfAlgebra.QuantumDifferentialOperatorsSanity

open Coalgebra TensorProduct WithConv

section General

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The product of the Heisenberg double on pure tensors:
`(f ⊗ u)(f' ⊗ u') = ∑ f (u₁ ▷ f') ⊗ u₂ u'`, where `(h ▷ f')(x) = f'(x h)`. -/
theorem heisenbergDoubleMul_tmul (f f' : WithConv (Module.Dual k H)) (u u' : H) :
    heisenbergDoubleMul k H (f ⊗ₜ u) (f' ⊗ₜ u') =
      ∑ i ∈ (ℛ k u).index,
        (f * toConv (f'.ofConv ∘ₗ LinearMap.mulRight k ((ℛ k u).left i))) ⊗ₜ
          ((ℛ k u).right i * u') := by
  simp only [heisenbergDoubleMul, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  conv_lhs => rw [← (ℛ k u).eq]
  simp only [tmul_sum, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  rfl

/-- A pure tensor of a matrix coefficient and an ad-locally finite element lies in `D_q`. -/
theorem tmul_mem {f : WithConv (Module.Dual k H)} (hf : f ∈ finiteDual k H) {u : H}
    (hu : u ∈ adLocallyFinitePart k H) : f ⊗ₜ u ∈ quantumDifferentialOperators k H :=
  ⟨⟨f, hf⟩ ⊗ₜ ⟨u, hu⟩, rfl⟩

/-- The unit `ε ⊗ 1` of the Heisenberg double lies in `D_q`. -/
theorem one_mem : (1 : WithConv (Module.Dual k H)) ⊗ₜ (1 : H) ∈ quantumDifferentialOperators k H :=
  tmul_mem (OneMemClass.one_mem _) AdLocallyFiniteSanity.one_mem

/-- The matrix coefficients are stable under the left coregular action `(h ▷ f)(x) = f(x h)`. -/
theorem coregular_mem {f : WithConv (Module.Dual k H)} (hf : f ∈ finiteDual k H) (h : H) :
    toConv (f.ofConv ∘ₗ LinearMap.mulRight k h) ∈ finiteDual k H := by
  obtain ⟨X, v, φ, rfl⟩ := hf
  refine ⟨X, X.ρ h v, φ, WithConv.ofConv_injective (LinearMap.ext fun x => ?_)⟩
  simp

/-- `D_q` is closed under the product of the Heisenberg double. -/
theorem mul_mem {x y : WithConv (Module.Dual k H) ⊗[k] H}
    (hx : x ∈ quantumDifferentialOperators k H) (hy : y ∈ quantumDifferentialOperators k H) :
    heisenbergDoubleMul k H x y ∈ quantumDifferentialOperators k H := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simpa only [map_add, LinearMap.add_apply] using add_mem hs hs'
  | tmul f u =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simpa only [map_add] using add_mem ht ht'
    | tmul f' u' =>
      obtain ⟨z, hz⟩ := comul_mem_range_adLocallyFinitePart u.2
      simp only [heisenbergDoubleMul, TensorProduct.curry_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
        Submodule.subtype_apply]
      rw [← hz]
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simpa only [map_add, tmul_add, add_tmul] using add_mem hz hz'
      | tmul a b =>
        convert tmul_mem (MulMemClass.mul_mem f.2 (coregular_mem f'.2 a))
          (AdLocallyFiniteSanity.mul_mem b.2 u'.2) using 1
        simp
        rfl

/-- Contracting the second factor of an element of `D_q` with a functional gives a matrix
coefficient. -/
theorem rid_lTensor_mem {t : WithConv (Module.Dual k H) ⊗[k] H}
    (ht : t ∈ quantumDifferentialOperators k H) (φ : Module.Dual k H) :
    TensorProduct.rid k _ (φ.lTensor _ t) ∈ finiteDual k H := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simpa only [map_add] using add_mem hs hs'
  | tmul f u => exact Subalgebra.smul_mem _ f.2 _

/-- Contracting the first factor of an element of `D_q` with a functional gives an ad-locally finite
element. -/
theorem lid_rTensor_mem {t : WithConv (Module.Dual k H) ⊗[k] H}
    (ht : t ∈ quantumDifferentialOperators k H) (ψ : Module.Dual k (WithConv (Module.Dual k H))) :
    TensorProduct.lid k _ (ψ.rTensor _ t) ∈ adLocallyFinitePart k H := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simpa only [map_add] using add_mem hs hs'
  | tmul f u => exact Submodule.smul_mem _ _ u.2

/-- For a finite-dimensional Hopf algebra `D_q` is the whole Heisenberg double: every functional is
a matrix coefficient of the regular module, and every element is ad-locally finite. -/
theorem eq_top_of_finite {H : Type u} [Ring H] [HopfAlgebra k H] [Module.Finite k H] :
    quantumDifferentialOperators k H = ⊤ := by
  refine eq_top_iff.2 fun t _ => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add s s' hs hs' => exact add_mem (hs trivial) (hs' trivial)
  | tmul f u =>
    refine tmul_mem ⟨⟨H, Algebra.lmul k H⟩, 1, f.ofConv, ?_⟩ ?_
    · refine WithConv.ofConv_injective (LinearMap.ext fun x => ?_)
      simp
    · rw [AdLocallyFiniteSanity.eq_top_of_finite]
      exact Submodule.mem_top

end General

section Integers

variable {k : Type*} [Field k]

/-- On the group algebra of `ℤ` the coefficient `δ₁` of the unit is no matrix coefficient of a
finite-dimensional module: for `δ₁ = φ(· v)` the vectors `n · v`, `n ∈ ℕ`, would be linearly
independent. -/
theorem coeffOne_notMem_finiteDual :
    toConv ((MonoidAlgebra.basis (Multiplicative ℤ) k).coord 1) ∉
      finiteDual k (MonoidAlgebra k (Multiplicative ℤ)) := by
  rintro ⟨X, v, φ, hX⟩
  have hf : ∀ n : ℤ, φ (X.ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd n)) v) =
      if n = 0 then 1 else 0 := fun n => by
    have h := LinearMap.congr_fun (WithConv.toConv_injective hX)
      (MonoidAlgebra.of k _ (Multiplicative.ofAdd n))
    refine Eq.trans h ?_
    rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [ofAdd_eq_one]
  let u : ℕ → X := fun i => X.ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (i : ℤ))) v
  have hli : LinearIndependent k u := by
    rw [linearIndependent_iff']
    intro s g hg m hm
    have hstep : ∀ i : ℕ, φ (X.ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-(m : ℤ)))) (u i)) =
        if i = m then 1 else 0 := fun i => by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← ofAdd_add, hf]
      exact if_congr (by omega) rfl rfl
    have h := congrArg
      (fun w => φ (X.ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-(m : ℤ)))) w)) hg
    simpa only [map_sum, map_smul, map_zero, hstep, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hm, if_true] using h
  have := hli.finite
  exact not_finite ℕ

/-- The first factor of `D_q` is the restricted dual: on the group algebra of `ℤ` the element
`δ₁ ⊗ 1` of the Heisenberg double, `δ₁` the coefficient of the unit, does not lie in `D_q`. -/
theorem coeffOne_tmul_one_notMem :
    toConv ((MonoidAlgebra.basis (Multiplicative ℤ) k).coord 1) ⊗ₜ
        (1 : MonoidAlgebra k (Multiplicative ℤ)) ∉
      quantumDifferentialOperators k (MonoidAlgebra k (Multiplicative ℤ)) := by
  intro h
  have h1 := rid_lTensor_mem h (counit : MonoidAlgebra k (Multiplicative ℤ) →ₗ[k] k)
  rw [LinearMap.lTensor_tmul, Bialgebra.counit_one, TensorProduct.rid_tmul, one_smul] at h1
  exact coeffOne_notMem_finiteDual h1

end Integers

section QuantumGroup

open QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} [Unique I]

/-- In `D_q` of `U_q(𝔰𝔩₂)` the generator `E` occurs: `ε ⊗ E` lies in `D_q`. -/
theorem one_tmul_E_mem (C : CartanDatum I) :
    (1 : WithConv (Module.Dual k (Uq k q (RootDatum.rootLattice C)))) ⊗ₜ
        Uq.E k q (RootDatum.rootLattice C) default ∈
      quantumDifferentialOperators k (Uq k q (RootDatum.rootLattice C)) :=
  tmul_mem (OneMemClass.one_mem _) (AdLocallyFiniteSanity.E_mem _)

/-- The second factor of `D_q` is the ad-locally finite part and not the whole quantum group: for
`U_q(𝔰𝔩₂)` with `q` not a root of unity `ε ⊗ F` does not lie in `D_q`. -/
theorem one_tmul_F_notMem (C : CartanDatum I) (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    (1 : WithConv (Module.Dual k (Uq k q (RootDatum.rootLattice C)))) ⊗ₜ
        Uq.F k q (RootDatum.rootLattice C) default ∉
      quantumDifferentialOperators k (Uq k q (RootDatum.rootLattice C)) := by
  intro h
  have h1 := lid_rTensor_mem h
    (LinearMap.applyₗ (1 : Uq k q (RootDatum.rootLattice C)) ∘ₗ
      (WithConv.linearEquiv k (Module.Dual k (Uq k q (RootDatum.rootLattice C)))).toLinearMap)
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  refine AdLocallyFiniteSanity.F_notMem (k := k) C hq ?_
  simpa using h1

end QuantumGroup

end HopfAlgebra.QuantumDifferentialOperatorsSanity
