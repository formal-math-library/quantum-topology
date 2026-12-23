import Canon.SU2Rep.RepSpace
import Canon.Lemmas.SharedLemmasB.IrreducibleModuli
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.HomTopology
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Goldman.RepresentationSpace

/-!
# Tests for the `SU(2)`-representation space of a group

Classes are conjugacy classes under `SU(2)`, and two representations have the same class exactly
when they have the same character.  The representation space is compact and Hausdorff, its
topology is the coarsest one for which the trace functions are continuous, and the
representation space of the infinite cyclic group is the interval `[-2, 2]`; that of `ℤ × ℤ`,
the fundamental group of the torus, is the surface `x² + y² + z² - x y z = 4` in the cube
`[-2, 2]³`.  The irreducible locus is open, empty for commutative groups, and is the locus where
conjugation by `SU(2)/{±1}` is free; for the free group on two generators it is dense and is an
open subset of `ℝ³` in the coordinates given by three traces, and it is dense for the group of
a closed orientable surface of genus at least two, with an explicit point in genus two.
Restriction is the graph of a continuous map, functorial, injective along surjections, and
insensitive to inner automorphisms, so that the representation space of a fundamental group does
not depend on the base point; an irreducible class of `Γ` is the restriction of exactly two
classes of `Γ × ℤ`.  For the group of a closed oriented surface, the irreducible locus is the
moduli space of irreducible flat `SU(n)`-connections of `Canon.QuantumRep.SUn.Moduli` for `n = 2`
and trivial central holonomy.
-/

namespace SU2Rep

open Matrix

section General

variable {Γ Γ' Γ'' : Type*} [Group Γ] [Group Γ'] [Group Γ'']

/-- Value. The conjugate of `ρ` by `g` sends `γ` to `g * ρ γ * g⁻¹`. -/
theorem conj_apply (g : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (γ : Γ) : conj g ρ γ = g * ρ γ * g⁻¹ :=
  rfl

/-- Property. Every point of the representation space is the class of a representation. -/
theorem RepSpace.mk_surjective :
    Function.Surjective (RepSpace.mk : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → RepSpace Γ) :=
  Quotient.mk_surjective

/-- Property. Two representations have the same class in the representation space exactly when
one is obtained from the other by conjugating all its values with one element of `SU(2)`. -/
theorem RepSpace.mk_eq_mk_iff (ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ = RepSpace.mk σ ↔
      ∃ g : specialUnitaryGroup (Fin 2) ℂ, ∀ γ : Γ, g * ρ γ * g⁻¹ = σ γ := by
  refine Quotient.eq.trans ?_
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun γ => rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, MonoidHom.ext hg⟩

/-- Property. A representation and its conjugates have the same class. -/
theorem RepSpace.mk_conj (g : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : RepSpace.mk (conj g ρ) = RepSpace.mk ρ :=
  ((RepSpace.mk_eq_mk_iff ρ (conj g ρ)).2 ⟨g, fun _ => rfl⟩).symm

/-- Property. The topology on the representations is the one that `Goldman.homTopology` puts on
the representations in any topological group. -/
theorem homTopology_eq_goldman :
    homTopology Γ = Goldman.homTopology Γ (specialUnitaryGroup (Fin 2) ℂ) :=
  @Topology.IsInducing.eq_induced _ _ (homTopology Γ) _ _ isInducing_homTopology

/-- Property. The class map from the representations, with the topology of pointwise
convergence, onto the representation space is continuous and open, and a map out of the
representation space is continuous as soon as it is so on representations. -/
theorem RepSpace.isOpenQuotientMap_mk :
    @IsOpenQuotientMap _ _ (homTopology Γ) _ (RepSpace.mk (Γ := Γ)) := by
  let _ := homTopology Γ
  exact ⟨RepSpace.mk_surjective, continuous_coinduced_rng,
    isOpenMap_quotient_mk isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl⟩

/-- Property. The representation space of any group is compact. -/
theorem RepSpace.compactSpace : CompactSpace (RepSpace Γ) := by
  let _ := homTopology Γ
  exact compactSpace_quotient isInducing_homTopology (conjSetoid Γ)

/-- Property. The representation space of any group is Hausdorff. -/
theorem RepSpace.t2Space : T2Space (RepSpace Γ) := by
  let _ := homTopology Γ
  exact t2Space_quotient isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl

/-- Property. For each `γ` in `Γ` the trace of `ρ γ`, a real number, depends only on the class
of `ρ`, and depends continuously on it. -/
theorem RepSpace.exists_continuous_trace (γ : Γ) :
    ∃ f : RepSpace Γ → ℝ, Continuous f ∧
      ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
        ((f (RepSpace.mk ρ) : ℝ) : ℂ) = Matrix.trace (ρ γ).1 := by
  let _ := homTopology Γ
  have hw : ∀ ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (conjSetoid Γ).r ρ σ →
      2 * ((ρ γ).1 0 0).re = 2 * ((σ γ).1 0 0).re := by
    rintro ρ σ ⟨g, rfl⟩
    rw [conj_apply, re_apply_zero_zero_conj]
  refine ⟨Quotient.lift (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => 2 * ((ρ γ).1 0 0).re) hw,
    ?_, fun ρ => (trace_su2 (ρ γ)).symm⟩
  refine continuous_coinduced_dom.2 ?_
  have h1 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ γ).1 0 0 :=
    (continuous_subtype_val.comp (continuous_eval isInducing_homTopology γ)).matrix_elem 0 0
  exact continuous_const.mul (Complex.continuous_re.comp h1)

/-- Property. The character determines the class: two representations have the same class in
the representation space exactly when their values have the same traces.  So the representation
space is the space of characters of `Γ` in `SU(2)`. -/
theorem RepSpace.mk_eq_mk_iff_trace (ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ = RepSpace.mk σ ↔ ∀ γ : Γ, Matrix.trace (ρ γ).1 = Matrix.trace (σ γ).1 := by
  constructor
  · intro h γ
    obtain ⟨g, hg⟩ := (RepSpace.mk_eq_mk_iff ρ σ).1 h
    rw [← hg γ, trace_conj]
  · intro h
    have h1 : ∀ γ : Γ, ((ρ γ).1 0 0).re = ((σ γ).1 0 0).re := fun γ => by
      have h2 := h γ
      rw [trace_su2, trace_su2] at h2
      have := Complex.ofReal_injective h2
      linarith
    exact (RepSpace.mk_eq_mk_iff ρ σ).2 (exists_conj_eq_of_forall_re_eq ρ σ h1)

/-- Property. The topology of the representation space is the natural one for which the trace
functions are continuous: the map sending a class to its character `γ ↦ tr ρ(γ)` is a closed
embedding of the representation space into the product of copies of the real line indexed by
`Γ`.  So a subset is open exactly when it is defined by open conditions on traces. -/
theorem RepSpace.exists_isClosedEmbedding_character :
    ∃ χ : RepSpace Γ → Γ → ℝ, Topology.IsClosedEmbedding χ ∧
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ),
        ((χ (RepSpace.mk ρ) γ : ℝ) : ℂ) = Matrix.trace (ρ γ).1 := by
  let _ := homTopology Γ
  obtain ⟨χ, hχ, hval⟩ := SU2Rep.exists_isClosedEmbedding_character (Γ := Γ) isInducing_homTopology
    (conjSetoid Γ) (fun _ _ => Iff.rfl)
  refine ⟨χ, hχ, fun ρ γ => ?_⟩
  have h1 : χ (RepSpace.mk ρ) γ = (Matrix.trace (ρ γ).1).re := hval ρ γ
  rw [h1, trace_su2, Complex.ofReal_re]

end General

section Cyclic

/-- Example. The representation space of the infinite cyclic group is a closed interval: the
trace of the image of the generator `1` identifies it, as a topological space, with `[-2, 2]`. -/
theorem RepSpace.exists_homeomorph_int :
    ∃ e : RepSpace (Multiplicative ℤ) ≃ₜ Set.Icc (-2 : ℝ) 2,
      ∀ ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
        (((e (RepSpace.mk ρ) : ℝ)) : ℂ) = Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 := by
  let _ := homTopology (Multiplicative ℤ)
  have hb : ∀ A : specialUnitaryGroup (Fin 2) ℂ,
      2 * (A.1 0 0).re ∈ Set.Icc (-2 : ℝ) 2 := by
    intro A
    have := re_sq_le_one A
    constructor <;> nlinarith
  have hw : ∀ ρ σ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      (conjSetoid (Multiplicative ℤ)).r ρ σ →
      (⟨2 * ((ρ (Multiplicative.ofAdd 1)).1 0 0).re, hb _⟩ : Set.Icc (-2 : ℝ) 2) =
        ⟨2 * ((σ (Multiplicative.ofAdd 1)).1 0 0).re, hb _⟩ := by
    rintro ρ σ ⟨g, rfl⟩
    apply Subtype.ext
    show _ = 2 * ((g * ρ (Multiplicative.ofAdd 1) * g⁻¹).1 0 0).re
    rw [re_apply_zero_zero_conj]
  let f : RepSpace (Multiplicative ℤ) → Set.Icc (-2 : ℝ) 2 :=
    Quotient.lift (fun ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ =>
      (⟨2 * ((ρ (Multiplicative.ofAdd 1)).1 0 0).re, hb _⟩ : Set.Icc (-2 : ℝ) 2)) hw
  have hf : ∀ ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      ((f (RepSpace.mk ρ) : ℝ)) = 2 * ((ρ (Multiplicative.ofAdd 1)).1 0 0).re := fun ρ => rfl
  have hcont : Continuous f := by
    refine continuous_coinduced_dom.2 ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ =>
        (ρ (Multiplicative.ofAdd 1)).1 0 0 :=
      (continuous_subtype_val.comp (continuous_eval isInducing_homTopology _)).matrix_elem 0 0
    exact continuous_const.mul (Complex.continuous_re.comp h1)
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨σ, rfl⟩ := Quotient.mk_surjective y
    have h1 : ((ρ (Multiplicative.ofAdd 1)).1 0 0).re =
        ((σ (Multiplicative.ofAdd 1)).1 0 0).re := by
      have := congrArg Subtype.val hxy
      have h2 : 2 * ((ρ (Multiplicative.ofAdd 1)).1 0 0).re =
          2 * ((σ (Multiplicative.ofAdd 1)).1 0 0).re := this
      linarith
    obtain ⟨g, hg⟩ := isConj_iff.1 ((isConj_iff_re_eq _ _).2 h1)
    refine Quotient.sound ⟨g, ?_⟩
    apply MonoidHom.ext_mint
    exact hg
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht1, ht2⟩
    have hc : (t / 2) ^ 2 ≤ 1 := by nlinarith
    have hz : Complex.normSq ⟨t / 2, Real.sqrt (1 - (t / 2) ^ 2)⟩ = 1 := by
      rw [Complex.normSq_mk, Real.mul_self_sqrt (by linarith)]
      ring
    refine ⟨RepSpace.mk (zpowersHom _ (su2Diag _ hz)), ?_⟩
    apply Subtype.ext
    rw [hf]
    simp [su2Diag, su2Mk]
    ring
  have : CompactSpace (RepSpace (Multiplicative ℤ)) :=
    compactSpace_quotient isInducing_homTopology (conjSetoid (Multiplicative ℤ))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont, ?_⟩
  intro ρ
  rw [trace_su2]
  exact congrArg _ (hf ρ)

end Cyclic

section Values

variable {Γ : Type*} [Group Γ]

/-- Degenerate case. The representation space of a trivial group is a single point. -/
theorem RepSpace.subsingleton_of_subsingleton [Subsingleton Γ] : Subsingleton (RepSpace Γ) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨σ, rfl⟩ := Quotient.mk_surjective y
  have : ρ = σ := MonoidHom.ext fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one]
  rw [this]

/-- Non-example. Only the trivial representation has the class of the trivial representation:
this class is a fixed point of conjugation. -/
theorem RepSpace.mk_eq_mk_one_iff (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ = RepSpace.mk 1 ↔ ρ = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h2 : ∀ γ : Γ, g * ρ γ * g⁻¹ = 1 := fun γ => congrArg (fun τ => τ γ) hg
    refine MonoidHom.ext fun γ => ?_
    have h3 := h2 γ
    rw [mul_inv_eq_one] at h3
    exact mul_left_cancel (h3.trans (mul_one g).symm)
  · rintro rfl
    rfl

/-- Non-example. Distinct representations may have the same class: the identity representation
of `SU(2)` and its conjugate by `diag(i, -i)` are different, and their classes coincide. -/
theorem RepSpace.mk_not_injective :
    ¬ Function.Injective
      (RepSpace.mk : (specialUnitaryGroup (Fin 2) ℂ →* specialUnitaryGroup (Fin 2) ℂ) → _) := by
  intro hinj
  have h1 : RepSpace.mk (conj (su2Mk Complex.I 0 (by simp)) (MonoidHom.id _)) =
      RepSpace.mk (MonoidHom.id (specialUnitaryGroup (Fin 2) ℂ)) :=
    Quotient.sound ((conjSetoid _).symm ⟨_, rfl⟩)
  have h2 := congrArg (fun τ : specialUnitaryGroup (Fin 2) ℂ →* specialUnitaryGroup (Fin 2) ℂ =>
    (τ (su2Mk 0 1 (by simp))).1 0 1) (hinj h1)
  simp [conj, su2Mk, coe_inv_su2, Matrix.mul_apply, Fin.sum_univ_two] at h2
  have h3 := congrArg Complex.re h2
  norm_num at h3

end Values

section IrreducibleLocus

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- Property. The class of a representation lies in the irreducible locus exactly when the
representation is irreducible: the choice of the representative of a class does not matter. -/
theorem mk_mem_irreducibleLocus (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ ∈ irreducibleLocus Γ ↔ IsIrreducible ρ := by
  constructor
  · rintro ⟨σ, hσ, hirr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hσ
    have h1 := (forall_invariant_iff_exists_not_commute σ).1 hirr
    refine (forall_invariant_iff_exists_not_commute (conj g σ)).2 ?_
    obtain ⟨γ, δ, hne⟩ := h1
    refine ⟨γ, δ, fun h => hne ?_⟩
    have h2 : g * σ γ * g⁻¹ * (g * σ δ * g⁻¹) = g * σ δ * g⁻¹ * (g * σ γ * g⁻¹) := h
    have h3 : g * (σ γ * σ δ) * g⁻¹ = g * (σ δ * σ γ) * g⁻¹ := by
      simpa [mul_assoc] using h2
    exact mul_left_cancel (mul_right_cancel h3)
  · intro h
    exact ⟨ρ, rfl, h⟩

/-- Example. The free group on two generators has a representation sending the generators to
`diag(i, -i)` and to the matrix with rows `(0, 1)` and `(-1, 0)` (the quaternion units `i` and
`j`), and its class lies in the irreducible locus. -/
theorem exists_mk_quaternion_mem_irreducibleLocus :
    ∃ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      (ρ (FreeGroup.of 0)).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ (FreeGroup.of 1)).1 = !![0, 1; -1, 0] ∧
      RepSpace.mk ρ ∈ irreducibleLocus (FreeGroup (Fin 2)) := by
  refine ⟨FreeGroup.lift fun k : Fin 2 =>
    if k = 0 then su2Mk Complex.I 0 (by simp) else su2Mk 0 1 (by simp), ?_, ?_, ?_⟩
  · simp [su2Mk]
  · simp [su2Mk]
  rw [mk_mem_irreducibleLocus]
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨FreeGroup.of 0, FreeGroup.of 1, ?_⟩
  simp only [FreeGroup.lift_apply_of]
  intro h
  have := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [su2Mk] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- Non-example. The class of the trivial representation is not in the irreducible locus. -/
theorem mk_one_notMem_irreducibleLocus :
    RepSpace.mk (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) ∉ irreducibleLocus Γ := by
  rw [mk_mem_irreducibleLocus]
  intro h
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
  exact hne rfl

/-- Value. The irreducible locus of a commutative group is empty. -/
theorem irreducibleLocus_eq_empty_of_commGroup {A : Type*} [CommGroup A] :
    irreducibleLocus A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨ρ, -, hirr⟩
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 hirr
  apply hne
  rw [← map_mul, ← map_mul, mul_comm]

/-- Property. The irreducible locus is an open subset of the representation space. -/
theorem isOpen_irreducibleLocus : IsOpen (irreducibleLocus Γ) := by
  let _ := homTopology Γ
  have := t2Space_hom (Γ := Γ) isInducing_homTopology
  show @IsOpen _ (TopologicalSpace.coinduced RepSpace.mk (homTopology Γ)) (irreducibleLocus Γ)
  rw [isOpen_coinduced]
  have h : RepSpace.mk ⁻¹' irreducibleLocus Γ =
      ⋃ (γ : Γ) (δ : Γ), {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ρ γ * ρ δ ≠ ρ δ * ρ γ} := by
    ext ρ
    rw [Set.mem_preimage, mk_mem_irreducibleLocus]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact forall_invariant_iff_exists_not_commute ρ
  rw [h]
  refine isOpen_iUnion fun γ => isOpen_iUnion fun δ => ?_
  have hγ := continuous_eval (Γ := Γ) isInducing_homTopology γ
  have hδ := continuous_eval (Γ := Γ) isInducing_homTopology δ
  exact isOpen_ne_fun (hγ.mul hδ) (hδ.mul hγ)

/-- Property. The class of `ρ` lies in the irreducible locus exactly when `1` and `-1` are the
only elements of `SU(2)` fixing `ρ` under conjugation: the irreducible locus is where the
conjugation action of `SU(2)/{±1}` on representations is free. -/
theorem mk_mem_irreducibleLocus_iff_forall_conj_eq (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ ∈ irreducibleLocus Γ ↔
      ∀ g : specialUnitaryGroup (Fin 2) ℂ, conj g ρ = ρ →
        (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [mk_mem_irreducibleLocus]
  refine (forall_invariant_iff_exists_not_commute ρ).trans
    ((forall_conj_eq_iff_exists_not_commute ρ).symm.trans ?_)
  refine forall_congr' fun g => ?_
  constructor
  · intro h hg
    exact h fun γ => congrArg (fun τ : Γ →* specialUnitaryGroup (Fin 2) ℂ => τ γ) hg
  · intro h hg
    exact h (MonoidHom.ext hg)

/-- Example. The irreducible locus of the free group on two generators `a`, `b` is a manifold of
dimension three covered by one chart: the traces of `a`, `b`, `ab` are continuous functions on
the representation space, and they map the irreducible locus homeomorphically onto the open set
of the points `(x, y, z)` of `ℝ³` with `|x| < 2` and `x² + y² + z² - xyz - 4 < 0`. -/
theorem exists_isOpenEmbedding_irreducibleLocus_freeGroup_two :
    ∃ c : RepSpace (FreeGroup (Fin 2)) → EuclideanSpace ℝ (Fin 3),
      (∀ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
        ((c (RepSpace.mk ρ) 0 : ℝ) : ℂ) = Matrix.trace (ρ (FreeGroup.of 0)).1 ∧
        ((c (RepSpace.mk ρ) 1 : ℝ) : ℂ) = Matrix.trace (ρ (FreeGroup.of 1)).1 ∧
        ((c (RepSpace.mk ρ) 2 : ℝ) : ℂ) =
          Matrix.trace (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1) ∧
      Continuous c ∧
      Topology.IsOpenEmbedding (fun x : irreducibleLocus (FreeGroup (Fin 2)) => c x) ∧
      Set.range (fun x : irreducibleLocus (FreeGroup (Fin 2)) => c x) =
        {p | |p 0| < 2 ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 - 4 < 0} := by
  let _ := homTopology (FreeGroup (Fin 2))
  obtain ⟨c, hc, hcont, hemb, hrange⟩ := exists_isOpenEmbedding_traceTriple isInducing_homTopology
    (conjSetoid (FreeGroup (Fin 2))) (fun _ _ => Iff.rfl) (irreducibleLocus (FreeGroup (Fin 2)))
    (fun ρ => (mk_mem_irreducibleLocus ρ).trans (forall_invariant_iff_exists_not_commute ρ))
  have hre : ∀ A : specialUnitaryGroup (Fin 2) ℂ,
      (((Matrix.trace A.1).re : ℝ) : ℂ) = Matrix.trace A.1 := by
    intro A
    rw [trace_su2, Complex.ofReal_re]
  refine ⟨c, fun ρ => ?_, hcont, hemb, hrange⟩
  have h1 : c (RepSpace.mk ρ) = traceTriple ρ := hc ρ
  rw [h1]
  exact ⟨hre _, hre _, hre _⟩

/-- Property. The irreducible locus of the free group on two generators is dense in its
representation space: every representation is a limit of irreducible ones. -/
theorem dense_irreducibleLocus_freeGroup_two : Dense (irreducibleLocus (FreeGroup (Fin 2))) := by
  let _ := homTopology (FreeGroup (Fin 2))
  have h1 := dense_setOf_not_commute_freeGroup_two
    (isInducing_homTopology (Γ := FreeGroup (Fin 2)))
  have h2 := (RepSpace.mk_surjective (Γ := FreeGroup (Fin 2))).denseRange.dense_image
    continuous_coinduced_rng h1
  refine h2.mono ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact (mk_mem_irreducibleLocus ρ).2
    ((forall_invariant_iff_exists_not_commute ρ).2 ⟨_, _, hρ⟩)

/-- Property. An irreducible representation sends every central element of the group to `1` or
to `-1`. -/
theorem apply_eq_one_or_neg_one_of_central (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) (t : Γ) (ht : ∀ γ : Γ, t * γ = γ * t) :
    (ρ t : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (ρ t : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  refine (mk_mem_irreducibleLocus_iff_forall_conj_eq ρ).1 hρ (ρ t) (MonoidHom.ext fun γ => ?_)
  show ρ t * ρ γ * (ρ t)⁻¹ = ρ γ
  rw [← map_mul, ht γ, map_mul, mul_inv_cancel_right]

end IrreducibleLocus

section Surface

open scoped commutatorElement

/-- Example. The group of the closed surface of genus two, with generators `a₁`, `b₁`, `a₂`,
`b₂` and the relation `[a₁, b₁] [a₂, b₂] = 1`, has a representation sending `a₁`, `b₁`, `a₂`,
`b₂` to the quaternion units `i`, `j`, `j`, `i`, that is to `diag(i, -i)` and to the matrix with
rows `(0, 1)` and `(-1, 0)`.  Its class lies in the irreducible locus of the surface group. -/
theorem exists_mk_mem_irreducibleLocus_surfaceGroup_two :
    ∃ ρ : PresentedGroup {⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
          ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆} →* specialUnitaryGroup (Fin 2) ℂ,
      (ρ (PresentedGroup.of 0)).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ (PresentedGroup.of 1)).1 = !![0, 1; -1, 0] ∧
      (ρ (PresentedGroup.of 2)).1 = !![0, 1; -1, 0] ∧
      (ρ (PresentedGroup.of 3)).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      RepSpace.mk ρ ∈ irreducibleLocus (PresentedGroup
        {⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
          ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆}) := by
  set qi : specialUnitaryGroup (Fin 2) ℂ := su2Mk Complex.I 0 (by simp) with hqi
  set qj : specialUnitaryGroup (Fin 2) ℂ := su2Mk 0 1 (by simp) with hqj
  have hrel : ∀ r ∈ ({⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
      ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆} : Set (FreeGroup (Fin 4))),
      FreeGroup.lift ![qi, qj, qj, qi] r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, map_mul, map_commutatorElement, map_commutatorElement]
    simp only [FreeGroup.lift_apply_of]
    show ⁅qi, qj⁆ * ⁅qj, qi⁆ = 1
    rw [← commutatorElement_inv qi qj, mul_inv_cancel]
  refine ⟨PresentedGroup.toGroup hrel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PresentedGroup.toGroup.of]
    simp [hqi, su2Mk]
  · rw [PresentedGroup.toGroup.of]
    simp [hqj, su2Mk]
  · rw [PresentedGroup.toGroup.of]
    simp [hqj, su2Mk]
  · rw [PresentedGroup.toGroup.of]
    simp [hqi, su2Mk]
  rw [mk_mem_irreducibleLocus]
  refine (forall_invariant_iff_exists_not_commute _).2
    ⟨PresentedGroup.of 0, PresentedGroup.of 1, ?_⟩
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
  intro h
  have h1 : qi * qj = qj * qi := h
  have := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h1
  simp [hqi, hqj, su2Mk] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- Property. For `g ≥ 2` the irreducible locus is dense in the representation space of the
fundamental group of the closed orientable surface of genus `g`, the group with generators
`a i`, `b i` for `i < g` and the single relation `[a 0, b 0] ⋯ [a (g - 1), b (g - 1)] = 1`:
every representation of this group is a limit of irreducible ones. -/
theorem dense_irreducibleLocus_surfaceGroup (g : ℕ) (hg : 2 ≤ g)
    (a b : Fin g → FreeGroup (Fin g ⊕ Fin g)) (ha : ∀ i, a i = FreeGroup.of (Sum.inl i))
    (hb : ∀ i, b i = FreeGroup.of (Sum.inr i)) :
    Dense (irreducibleLocus (PresentedGroup {(List.ofFn fun i => ⁅a i, b i⁆).prod})) := by
  have hrels : ({(List.ofFn fun i => ⁅a i, b i⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) =
      {(List.ofFn fun i : Fin g =>
        ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i)⁆).prod} := by
    simp only [ha, hb]
  let _ := homTopology (PresentedGroup {(List.ofFn fun i => ⁅a i, b i⁆).prod})
  have h1 := dense_setOf_not_commute_surfaceGroup hg hrels isInducing_homTopology
  have h2 := (RepSpace.mk_surjective
    (Γ := PresentedGroup {(List.ofFn fun i => ⁅a i, b i⁆).prod})).denseRange.dense_image
    continuous_coinduced_rng h1
  refine h2.mono ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact (mk_mem_irreducibleLocus ρ).2 ((forall_invariant_iff_exists_not_commute ρ).2 hρ)

end Surface

section Restriction

variable {Γ Γ' Γ'' : Type*} [Group Γ] [Group Γ'] [Group Γ'']

/-- Value. The restriction along `f` of the class of `ρ` is the class of `ρ ∘ f`, whichever
representation of that class is taken. -/
theorem RepSpace.isRestriction_mk_iff (f : Γ' →* Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (y : RepSpace Γ') :
    RepSpace.IsRestriction f (RepSpace.mk ρ) y ↔ RepSpace.mk (ρ.comp f) = y := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hσ
    exact Quotient.sound ((conjSetoid Γ').symm ⟨g, rfl⟩)
  · exact fun h => ⟨ρ, rfl, h⟩

/-- Property. Restriction is a map: every class has exactly one restriction along `f`. -/
theorem RepSpace.existsUnique_isRestriction (f : Γ' →* Γ) (x : RepSpace Γ) :
    ∃! y, RepSpace.IsRestriction f x y := by
  obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
  exact ⟨RepSpace.mk (ρ.comp f), (RepSpace.isRestriction_mk_iff f ρ _).2 rfl,
    fun y hy => ((RepSpace.isRestriction_mk_iff f ρ y).1 hy).symm⟩

/-- Property. Restriction along the identity homomorphism is the identity: a class restricts to
itself and to nothing else. -/
theorem RepSpace.isRestriction_id_iff (x y : RepSpace Γ) :
    RepSpace.IsRestriction (MonoidHom.id Γ) x y ↔ x = y := by
  obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
  rw [RepSpace.isRestriction_mk_iff, MonoidHom.comp_id]

/-- Property. Restriction is contravariantly functorial: restricting along a composite `f ∘ f'`
is restricting along `f` and then along `f'`. -/
theorem RepSpace.isRestriction_comp_iff (f : Γ' →* Γ) (f' : Γ'' →* Γ') (x : RepSpace Γ)
    (z : RepSpace Γ'') :
    RepSpace.IsRestriction (f.comp f') x z ↔
      ∃ y, RepSpace.IsRestriction f x y ∧ RepSpace.IsRestriction f' y z := by
  obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
  rw [RepSpace.isRestriction_mk_iff]
  constructor
  · intro h
    exact ⟨RepSpace.mk (ρ.comp f), (RepSpace.isRestriction_mk_iff f ρ _).2 rfl,
      (RepSpace.isRestriction_mk_iff f' _ z).2 h⟩
  · rintro ⟨y, hy, hz⟩
    rw [RepSpace.isRestriction_mk_iff] at hy
    subst hy
    exact (RepSpace.isRestriction_mk_iff f' _ z).1 hz

/-- Property. Restriction along a homomorphism is the graph of a continuous map of
representation spaces. -/
theorem RepSpace.exists_continuous_isRestriction (f : Γ' →* Γ) :
    ∃ m : RepSpace Γ → RepSpace Γ', Continuous m ∧
      ∀ x y, RepSpace.IsRestriction f x y ↔ m x = y := by
  let _ := homTopology Γ
  let _ := homTopology Γ'
  refine ⟨Quotient.map (fun ρ => ρ.comp f) (by rintro ρ σ ⟨g, rfl⟩; exact ⟨g, rfl⟩), ?_, ?_⟩
  · refine continuous_coinduced_dom.2 ?_
    have h1 : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp f := by
      rw [(isInducing_homTopology (Γ := Γ')).continuous_iff]
      exact continuous_pi fun γ => continuous_eval isInducing_homTopology (f γ)
    have h2 : Continuous (RepSpace.mk : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → RepSpace Γ') :=
      continuous_coinduced_rng
    exact h2.comp h1
  · intro x y
    obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
    rw [RepSpace.isRestriction_mk_iff]
    rfl

/-- Property. Along the trivial homomorphism every class restricts to the class of the trivial
representation, and to nothing else. -/
theorem RepSpace.isRestriction_one_iff (x : RepSpace Γ) (y : RepSpace Γ') :
    RepSpace.IsRestriction (1 : Γ' →* Γ) x y ↔ y = RepSpace.mk 1 := by
  obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
  have h : ρ.comp (1 : Γ' →* Γ) = 1 := MonoidHom.ext fun γ => _root_.map_one ρ
  rw [RepSpace.isRestriction_mk_iff, h, eq_comm]

/-- Non-example. The class of a non-trivial representation is not the restriction of the class
of the trivial representation, along any homomorphism. -/
theorem RepSpace.not_isRestriction_mk_one (f : Γ' →* Γ)
    (σ : Γ' →* specialUnitaryGroup (Fin 2) ℂ) (hσ : σ ≠ 1) :
    ¬ RepSpace.IsRestriction f (RepSpace.mk 1) (RepSpace.mk σ) := by
  rw [RepSpace.isRestriction_mk_iff, MonoidHom.one_comp, eq_comm, RepSpace.mk_eq_mk_one_iff]
  exact hσ

/-- Property. Inner automorphisms of `Γ` act trivially on the representation space. -/
theorem RepSpace.isRestriction_conj_iff (γ : Γ) (x y : RepSpace Γ) :
    RepSpace.IsRestriction (MulAut.conj γ).toMonoidHom x y ↔ x = y := by
  obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
  have h : RepSpace.mk (ρ.comp (MulAut.conj γ).toMonoidHom) = RepSpace.mk ρ := by
    refine Quotient.sound ((conjSetoid Γ).symm ⟨ρ γ, MonoidHom.ext fun δ => ?_⟩)
    simp [conj]
  rw [RepSpace.isRestriction_mk_iff, h]

/-- Property. Restriction along a surjective homomorphism is injective: two classes with the
same restriction are equal. -/
theorem RepSpace.IsRestriction.eq_of_surjective {f : Γ' →* Γ} (hf : Function.Surjective f)
    {x x' : RepSpace Γ} {y : RepSpace Γ'} (hx : RepSpace.IsRestriction f x y)
    (hx' : RepSpace.IsRestriction f x' y) : x = x' := by
  obtain ⟨ρ, rfl, rfl⟩ := hx
  obtain ⟨σ, rfl, hσ⟩ := hx'
  obtain ⟨g, hg⟩ := Quotient.exact hσ
  refine (Quotient.sound ⟨g, MonoidHom.ext fun γ => ?_⟩ : RepSpace.mk σ = RepSpace.mk ρ).symm
  obtain ⟨γ', rfl⟩ := hf γ
  exact congrArg (fun τ : Γ' →* specialUnitaryGroup (Fin 2) ℂ => τ γ') hg

/-- Property. Restriction along a surjective homomorphism preserves and detects the irreducible
locus.  For a handlebody `H` with boundary `Σ` the inclusion induces a surjection of fundamental
groups, so restriction sends the irreducible locus of `H` into that of `Σ`. -/
theorem RepSpace.IsRestriction.mem_irreducibleLocus_iff {f : Γ' →* Γ}
    (hf : Function.Surjective f) {x : RepSpace Γ} {y : RepSpace Γ'}
    (h : RepSpace.IsRestriction f x y) : y ∈ irreducibleLocus Γ' ↔ x ∈ irreducibleLocus Γ := by
  have key : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      (∃ γ δ : Γ', (ρ.comp f) γ * (ρ.comp f) δ ≠ (ρ.comp f) δ * (ρ.comp f) γ) ↔
        ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ := by
    intro ρ
    constructor
    · rintro ⟨γ, δ, h⟩
      exact ⟨f γ, f δ, h⟩
    · rintro ⟨γ, δ, h⟩
      obtain ⟨γ', rfl⟩ := hf γ
      obtain ⟨δ', rfl⟩ := hf δ
      exact ⟨γ', δ', h⟩
  obtain ⟨ρ, rfl, rfl⟩ := h
  constructor
  · rintro ⟨σ, hσ, hirr⟩
    obtain ⟨g, hg⟩ := Quotient.exact hσ
    have hg' : conj g σ = ρ.comp f := hg
    have h1 := (forall_invariant_iff_exists_not_commute σ).1 hirr
    refine ⟨conj g⁻¹ ρ, ?_, ?_⟩
    · exact Quotient.sound ((conjSetoid Γ).symm ⟨g⁻¹, rfl⟩)
    · refine (forall_invariant_iff_exists_not_commute _).2 ((key _).1 ?_)
      have h2 : (conj g⁻¹ ρ).comp f = σ := by
        refine MonoidHom.ext fun γ => ?_
        have h3 : g * σ γ * g⁻¹ = ρ (f γ) := congrArg (fun τ => τ γ) hg'
        simp [conj, ← h3, mul_assoc]
      rw [h2]
      exact h1
  · rintro ⟨σ, hσ, hirr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hσ
    refine ⟨(conj g σ).comp f, rfl, (forall_invariant_iff_exists_not_commute _).2 ((key _).2 ?_)⟩
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hirr
    refine ⟨γ, δ, fun hc => hne ?_⟩
    have h3 : g * (σ γ * σ δ) * g⁻¹ = g * (σ δ * σ γ) * g⁻¹ := by
      simpa [conj, mul_assoc] using hc
    exact mul_left_cancel (mul_right_cancel h3)

/-- Value. The restriction, from the free group on two generators to the infinite cyclic group
generated by the first generator, of the class of `ρ` is the class of the representation of the
infinite cyclic group with generator going to `ρ a`. -/
theorem RepSpace.isRestriction_zpowersHom_mk
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.IsRestriction (zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 0)) (RepSpace.mk ρ)
      (RepSpace.mk (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (ρ (FreeGroup.of 0)))) := by
  rw [RepSpace.isRestriction_mk_iff]
  congr 1
  exact MonoidHom.ext_mint (by simp)

/-- Non-example. Along a homomorphism that is not surjective the restriction of an irreducible
class need not be irreducible: the restriction to the first generator of an irreducible class
of the free group on two generators is not. -/
theorem RepSpace.exists_isRestriction_notMem_irreducibleLocus :
    ∃ x ∈ irreducibleLocus (FreeGroup (Fin 2)), ∃ y ∉ irreducibleLocus (Multiplicative ℤ),
      RepSpace.IsRestriction (zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 0)) x y := by
  obtain ⟨ρ, -, -, hρ⟩ := exists_mk_quaternion_mem_irreducibleLocus
  refine ⟨_, hρ, _, ?_, RepSpace.isRestriction_zpowersHom_mk ρ⟩
  rw [irreducibleLocus_eq_empty_of_commGroup]
  exact Set.notMem_empty _

/-- Example. For a space `X` the representation space of the fundamental group does not depend
on the base point: two paths `p` and `q` from `x` to `y` induce the same restriction from the
representation space of `π₁(X, y)` to that of `π₁(X, x)`, since the two changes of base point
differ by an inner automorphism. -/
theorem RepSpace.isRestriction_fundamentalGroupMulEquivOfPath_iff {X : Type*}
    [TopologicalSpace X] {x y : X} (p q : Path x y) (a : RepSpace (FundamentalGroup X y))
    (b : RepSpace (FundamentalGroup X x)) :
    RepSpace.IsRestriction (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom a b ↔
      RepSpace.IsRestriction
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom a b := by
  have h1 : (p.trans (p.symm.trans q)).Homotopic ((p.trans p.symm).trans q) :=
    ⟨(Path.Homotopy.transAssoc p p.symm q).symm⟩
  have h2 : ((p.trans p.symm).trans q).Homotopic ((Path.refl _).trans q) :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflTransSymm p).symm⟩ (Path.Homotopic.refl q)
  have h3 : ((Path.refl _).trans q).Homotopic q := ⟨Path.Homotopy.reflTrans q⟩
  have h4 : (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom =
      (MulAut.conj (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (p.symm.trans q)))).toMonoidHom.comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom := by
    refine MonoidHom.ext fun f => ?_
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_congr ((h1.trans h2).trans h3)]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MonoidHom.coe_comp,
      Function.comp_apply]
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop]
  rw [h4, RepSpace.isRestriction_comp_iff]
  simp only [RepSpace.isRestriction_conj_iff, exists_eq_left']

/-- Value. Each irreducible class of `Γ` is the restriction of exactly two classes of the
product of `Γ` with an infinite cyclic group: the generator of the cyclic factor is central, so
it goes to `1` or to `-1`.  Thus the irreducible locus of the product is two copies of that of
`Γ`, and restriction is not injective in general. -/
theorem RepSpace.ncard_setOf_isRestriction_inl (x : RepSpace Γ) (hx : x ∈ irreducibleLocus Γ) :
    {y | RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x}.ncard = 2 := by
  obtain ⟨ρ, rfl, hirr⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, h3, h4, huniq⟩ := exists_extensions_prod_int ρ
    ((forall_invariant_iff_exists_not_commute ρ).1 hirr)
  have hne : RepSpace.mk ρ₁ ≠ RepSpace.mk ρ₂ := by
    intro h
    obtain ⟨g, hg⟩ := (RepSpace.mk_eq_mk_iff ρ₁ ρ₂).1 h
    have h5 := hg (1, Multiplicative.ofAdd 1)
    rw [h3, mul_one, mul_inv_cancel] at h5
    rw [← h5] at h4
    have h6 := congrFun (congrFun h4 0) 0
    have h7 : ((1 : specialUnitaryGroup (Fin 2) ℂ).1 0 0) = 1 := by
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
      simp
    rw [h7] at h6
    norm_num at h6
  have hset : {y | RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y
      (RepSpace.mk ρ)} = {RepSpace.mk ρ₁, RepSpace.mk ρ₂} := by
    ext y
    obtain ⟨σ, rfl⟩ := RepSpace.mk_surjective y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff,
      RepSpace.isRestriction_mk_iff]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (RepSpace.mk_eq_mk_iff _ _).1 h
      have h5 : (conj g σ).comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ :=
        MonoidHom.ext fun γ => hg γ
      rcases huniq (conj g σ) h5 with h6 | h6
      · left
        rw [← h6, RepSpace.mk_conj]
      · right
        rw [← h6, RepSpace.mk_conj]
    · rintro (h | h)
      · rw [← h1]
        exact (RepSpace.isRestriction_mk_iff _ σ _).1
          (h ▸ (RepSpace.isRestriction_mk_iff _ ρ₁ _).2 rfl)
      · rw [← h2]
        exact (RepSpace.isRestriction_mk_iff _ σ _).1
          (h ▸ (RepSpace.isRestriction_mk_iff _ ρ₂ _).2 rfl)
  rw [hset, Set.ncard_pair hne]

end Restriction

section Torus

/-- Example. The representation space of `ℤ × ℤ`, the fundamental group of the torus, is a
closed surface in `ℝ³`: the traces of the images of the generators `a = (1, 0)`, `b = (0, 1)`
and of `a b = (1, 1)` identify it, as a topological space, with the set of the points
`(x, y, z)` of the cube `[-2, 2]³` with `x² + y² + z² - x y z = 4`. -/
theorem RepSpace.exists_homeomorph_int_prod_int :
    ∃ e : RepSpace (Multiplicative ℤ × Multiplicative ℤ) ≃ₜ
        {p : EuclideanSpace ℝ (Fin 3) |
          (∀ i, |p i| ≤ 2) ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 = 4},
      ∀ ρ : Multiplicative ℤ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
        (((e (RepSpace.mk ρ) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) =
            Matrix.trace (ρ (Multiplicative.ofAdd 1, 1)).1 ∧
          (((e (RepSpace.mk ρ) : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) =
            Matrix.trace (ρ (1, Multiplicative.ofAdd 1)).1 ∧
          (((e (RepSpace.mk ρ) : EuclideanSpace ℝ (Fin 3)) 2 : ℝ) : ℂ) =
            Matrix.trace (ρ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)).1 := by
  -- the free group on two generators maps onto `ℤ × ℤ`
  set a : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 1, 1) with ha
  set b : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 1) with hb
  have hab : a * b = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
    simp [ha, hb]
  let π : FreeGroup (Fin 2) →* Multiplicative ℤ × Multiplicative ℤ := FreeGroup.lift ![a, b]
  have hπ0 : π (FreeGroup.of 0) = a := by simp [π]
  have hπ1 : π (FreeGroup.of 1) = b := by simp [π]
  have hπ : Function.Surjective π := by
    rintro ⟨m, n⟩
    refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd m) *
      FreeGroup.of 1 ^ (Multiplicative.toAdd n), ?_⟩
    rw [map_mul, map_zpow, map_zpow, hπ0, hπ1]
    ext
    · simp [ha, hb]
    · simp [ha, hb]
  let _ := homTopology (FreeGroup (Fin 2))
  -- restriction to the free group, as a continuous map
  obtain ⟨m, hmc, hm⟩ := RepSpace.exists_continuous_isRestriction π
  have hmk : ∀ ρ : Multiplicative ℤ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      m (RepSpace.mk ρ) = RepSpace.mk (ρ.comp π) := fun ρ =>
    (hm _ _).1 ((RepSpace.isRestriction_mk_iff π ρ _).2 rfl)
  -- the trace coordinates on the representation space of the free group
  obtain ⟨c, hc, hcont, -, -⟩ := exists_isOpenEmbedding_traceTriple isInducing_homTopology
    (conjSetoid (FreeGroup (Fin 2))) (fun _ _ => Iff.rfl) (irreducibleLocus (FreeGroup (Fin 2)))
    (fun ρ => (mk_mem_irreducibleLocus ρ).trans (forall_invariant_iff_exists_not_commute ρ))
  have hre : ∀ A : specialUnitaryGroup (Fin 2) ℂ,
      (((Matrix.trace A.1).re : ℝ) : ℂ) = Matrix.trace A.1 := by
    intro A
    rw [trace_su2, Complex.ofReal_re]
  -- the coordinates of a representation of `ℤ × ℤ`
  have hval : ∀ ρ : Multiplicative ℤ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      c (m (RepSpace.mk ρ)) 0 = 2 * ((ρ a).1 0 0).re ∧
        c (m (RepSpace.mk ρ)) 1 = 2 * ((ρ b).1 0 0).re ∧
        c (m (RepSpace.mk ρ)) 2 = 2 * ((ρ a * ρ b).1 0 0).re := by
    intro ρ
    have h1 : c (m (RepSpace.mk ρ)) = traceTriple (ρ.comp π) := by
      rw [hmk]
      exact hc (ρ.comp π)
    rw [h1, traceTriple_zero, traceTriple_one, traceTriple_two]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [MonoidHom.comp_apply, hπ0, hπ1]
  have hcomm : ∀ (ρ : Multiplicative ℤ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ),
      ρ a * ρ b = ρ b * ρ a := fun ρ => by rw [← map_mul, ← map_mul, mul_comm]
  have hmem : ∀ x : RepSpace (Multiplicative ℤ × Multiplicative ℤ),
      c (m x) ∈ {p : EuclideanSpace ℝ (Fin 3) |
        (∀ i, |p i| ≤ 2) ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 = 4} := by
    intro x
    obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
    obtain ⟨h0, h1, h2⟩ := hval ρ
    have key := (commute_iff_re_eq (ρ a) (ρ b)).1 (hcomm ρ)
    have b0 := re_sq_le_one (ρ a)
    have b1 := re_sq_le_one (ρ b)
    have b2 := re_sq_le_one (ρ a * ρ b)
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · show |c (m (RepSpace.mk ρ)) 0| ≤ 2
        rw [h0, abs_le]
        constructor <;> nlinarith
      · show |c (m (RepSpace.mk ρ)) 1| ≤ 2
        rw [h1, abs_le]
        constructor <;> nlinarith
      · show |c (m (RepSpace.mk ρ)) 2| ≤ 2
        rw [h2, abs_le]
        constructor <;> nlinarith
    · rw [h0, h1, h2]
      linear_combination 4 * key
  -- the coordinates separate the classes
  have hinj : ∀ x y : RepSpace (Multiplicative ℤ × Multiplicative ℤ),
      c (m x) = c (m y) → x = y := by
    intro x y hxy
    obtain ⟨ρ, rfl⟩ := RepSpace.mk_surjective x
    obtain ⟨σ, rfl⟩ := RepSpace.mk_surjective y
    have h1 : traceTriple (ρ.comp π) = traceTriple (σ.comp π) := by
      rw [← hc (ρ.comp π), ← hc (σ.comp π)]
      exact (congrArg c (hmk ρ)).symm.trans (hxy.trans (congrArg c (hmk σ)))
    refine RepSpace.IsRestriction.eq_of_surjective hπ
      ((RepSpace.isRestriction_mk_iff π ρ _).2 rfl)
      ((RepSpace.isRestriction_mk_iff π σ _).2 (Eq.symm ?_))
    refine (RepSpace.mk_eq_mk_iff_trace _ _).2 fun w => ?_
    obtain ⟨P, hP⟩ := exists_mvPolynomial_trace_eq_freeGroup_two w
    have e1 := hP (ρ.comp π)
    rw [h1, ← hP (σ.comp π)] at e1
    rw [← hre ((ρ.comp π) w), e1, hre]
  -- every point of the surface is the triple of traces of a pair of diagonal matrices
  have hsurj : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 2) →
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 = 4 →
      ∃ x : RepSpace (Multiplicative ℤ × Multiplicative ℤ), c (m x) = p := by
    intro p hbd heq
    have hp0 : (p 0 / 2) ^ 2 ≤ 1 := by
      have := abs_le.1 (hbd 0)
      nlinarith [this.1, this.2]
    have hp1 : (p 1 / 2) ^ 2 ≤ 1 := by
      have := abs_le.1 (hbd 1)
      nlinarith [this.1, this.2]
    set s := Real.sqrt (1 - (p 0 / 2) ^ 2) with hs
    set t₀ := Real.sqrt (1 - (p 1 / 2) ^ 2) with ht₀
    have hs2 : s ^ 2 = 1 - (p 0 / 2) ^ 2 := Real.sq_sqrt (by linarith)
    have ht2 : t₀ ^ 2 = 1 - (p 1 / 2) ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t₀ := Real.sqrt_nonneg _
    have hsq : (p 0 / 2 * (p 1 / 2) - p 2 / 2) ^ 2 = (s * t₀) ^ 2 := by
      rw [mul_pow, hs2, ht2]
      linear_combination (1 / 4 : ℝ) * heq
    obtain ⟨t, ht, hst⟩ : ∃ t : ℝ, t ^ 2 = 1 - (p 1 / 2) ^ 2 ∧
        s * t = p 0 / 2 * (p 1 / 2) - p 2 / 2 := by
      rcases le_total 0 (p 0 / 2 * (p 1 / 2) - p 2 / 2) with h | h
      · exact ⟨t₀, ht2, (sq_eq_sq₀ (mul_nonneg hs0 ht0) h).1 hsq.symm⟩
      · refine ⟨-t₀, by rw [neg_sq]; exact ht2, ?_⟩
        have h3 : s * t₀ = -(p 0 / 2 * (p 1 / 2) - p 2 / 2) :=
          (sq_eq_sq₀ (mul_nonneg hs0 ht0) (by linarith)).1 (by rw [neg_sq]; exact hsq.symm)
        linarith
    have hA : Complex.normSq ⟨p 0 / 2, s⟩ = 1 := by
      rw [Complex.normSq_mk]
      nlinarith
    have hB : Complex.normSq ⟨p 1 / 2, t⟩ = 1 := by
      rw [Complex.normSq_mk]
      nlinarith
    have hAB : Commute (su2Diag _ hA) (su2Diag _ hB) :=
      su2_commute_of_apply_one_zero (by simp [su2Diag, su2Mk]) (by simp [su2Diag, su2Mk])
    let ρ : Multiplicative ℤ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ :=
      MonoidHom.noncommCoprod (zpowersHom _ (su2Diag _ hA)) (zpowersHom _ (su2Diag _ hB))
        (fun m n => by
          simp only [zpowersHom_apply]
          exact hAB.zpow_zpow _ _)
    have hρa : ρ a = su2Diag _ hA := by simp [ρ, ha]
    have hρb : ρ b = su2Diag _ hB := by simp [ρ, hb]
    refine ⟨RepSpace.mk ρ, ?_⟩
    obtain ⟨h0, h1, h2⟩ := hval ρ
    ext i
    fin_cases i
    · show c (m (RepSpace.mk ρ)) 0 = p 0
      rw [h0, hρa]
      simp [su2Diag, su2Mk]
      ring
    · show c (m (RepSpace.mk ρ)) 1 = p 1
      rw [h1, hρb]
      simp [su2Diag, su2Mk]
      ring
    · show c (m (RepSpace.mk ρ)) 2 = p 2
      rw [h2, hρa, hρb, mul_su2Diag_apply_zero_zero]
      simp [su2Diag, su2Mk]
      linarith
  have : CompactSpace (RepSpace (Multiplicative ℤ × Multiplicative ℤ)) := RepSpace.compactSpace
  let f : RepSpace (Multiplicative ℤ × Multiplicative ℤ) →
      {p : EuclideanSpace ℝ (Fin 3) |
        (∀ i, |p i| ≤ 2) ∧ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 * p 2 = 4} :=
    fun x => ⟨c (m x), hmem x⟩
  have hf : Continuous f := (hcont.comp hmc).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => hinj x y (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp1, hp2⟩
    obtain ⟨x, hx⟩ := hsurj p hp1 hp2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun ρ => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hval ρ
  refine ⟨?_, ?_, ?_⟩
  · show ((c (m (RepSpace.mk ρ)) 0 : ℝ) : ℂ) = _
    rw [h0, trace_su2]
  · show ((c (m (RepSpace.mk ρ)) 1 : ℝ) : ℂ) = _
    rw [h1, trace_su2]
  · show ((c (m (RepSpace.mk ρ)) 2 : ℝ) : ℂ) = _
    rw [h2, ← map_mul, hab, trace_su2]

end Torus

section FlatConnections

open FlatConnection QuantumRep.SUn

attribute [local instance] homTopology

/-- Link. Let `a`, `b` be standard generators of `Γ`, as those of the fundamental group of a closed
oriented surface of genus `g`. The representation space of `Γ` is the moduli space of flat
`SU(2)`-connections on this surface with trivial central holonomy: the class of `ρ` goes to the
class of the tuple of the values `ρ (a j)`, `ρ (b j)`, with the value `1` at the centre. The
irreducible locus goes onto the moduli space of irreducible connections. -/
theorem exists_homeomorph_irreducibleModuli {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) :
    ∃ e : RepSpace Γ ≃ₜ SpecialUnitaryModuli g 2 0,
      e '' irreducibleLocus Γ = irreducibleModuli g 2 0 ∧
        ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
          ∃ x : centralHolonomyVariety g _ (specialUnitaryCentre 2 0),
            e (RepSpace.mk ρ) = Quotient.mk'' x ∧ x.1 none = 1 ∧
              ∀ j, x.1 (some (j, 0)) = ρ (a j) ∧ x.1 (some (j, 1)) = ρ (b j) :=
  ⟨SharedLemmasB.IrreducibleModuli.homeomorph hab,
    SharedLemmasB.IrreducibleModuli.image_irreducibleLocus hab,
    fun ρ => ⟨SharedLemmasB.IrreducibleModuli.toVariety hab ρ, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

end FlatConnections

end SU2Rep
