/-
Tests for systems of disjoint solid tori and the links formed by their cores.
-/
import Canon.Published2.SurgeryTori.Cores
import Canon.Published2.SolidTori.Core
import Canon.Published2.SolidTori.OpenFamily.Sanity
import Canon.Knot.Complement
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeBoundary

/-!
# Tests for `Published2.SurgeryTori.IsSolidTori` and `Published2.SurgeryTori.coreLink`

The example is a solid torus of revolution in three-space, whose core is the unknot.  Every link of
three-space and of the 3-sphere is formed by the cores of disjoint solid tori.  A solid torus taken
twice, a solid torus run through twice and a map that is constant are no systems of disjoint solid
tori.  The tubular neighbourhoods of a link `L` are the systems of disjoint solid tori whose cores
form `L`.
-/

namespace Published2.SurgeryTori.CoresSanity

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-! ### Systems of disjoint solid tori -/

/-- The maps `ν i` parametrize disjoint solid tori exactly if they are smooth immersions of `S¹ × ℂ`
that are injective and have disjoint images. -/
theorem isSolidTori_iff [IsManifold (𝓡 3) ∞ M] [T2Space M] (ν : Fin n → ℝ × ℂ → M) :
    IsSolidTori ν ↔
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ν i)) ∧
      (∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (ν i) p)) ∧
      ∀ i j s t w w', ν i (s, w) = ν j (t, w') ↔
        i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  constructor
  · rintro ⟨L, T, rfl⟩
    exact ⟨T.contMDiff, T.mfderiv_injective, fun i j s t w w' => T.apply_eq_iff⟩
  · rintro ⟨h1, h2, h3⟩
    have hp : ∀ i t w, ν i (t + 2 * Real.pi, w) = ν i (t, w) := fun i t w =>
      (h3 i i _ _ w w).2 ⟨rfl, rfl, 1, by simp⟩
    let L : Knot.Link (𝓡 3) M n :=
      { isManifold := inferInstance
        t2Space := inferInstance
        toFun := fun i t => ν i (t, 0)
        contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (h1 i) contDiff_id contDiff_const
        periodic' := fun i t => hp i t 0
        mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (h1 i) (hasDerivAt_id t)
          (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (h2 i _)
        injective' := fun i j s t h => ⟨((h3 i j s t 0 0).1 h).1, ((h3 i j s t 0 0).1 h).2.2⟩ }
    exact ⟨L, ⟨ν, h1, hp, h2, fun i j s t w w' => (h3 i j s t w w').1, fun _ _ => rfl⟩, rfl⟩

/-- Disjoint solid tori are the families of disjoint open solid tori whose maps are smooth
immersions, with the circle read as `ℝ` modulo `2π`. -/
theorem isSolidTori_iff_isOpenFamily [IsManifold (𝓡 3) ∞ M] [T2Space M] (ν : Fin n → ℝ × ℂ → M) :
    IsSolidTori ν ↔
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ν i)) ∧
      (∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (ν i) p)) ∧
      ∃ T : Fin n → Circle × ℂ → M, SolidTori.IsOpenFamily T ∧
        ∀ i t w, T i (Circle.exp t, w) = ν i (t, w) := by
  refine ⟨?_, fun ⟨h1, h2, T, hT, h⟩ => (isSolidTori_iff ν).2 ⟨h1, h2, fun i j s t w w' => ?_⟩⟩
  · rintro ⟨L, T, rfl⟩
    exact ⟨T.contMDiff, T.mfderiv_injective, _, (SolidTori.OpenFamilySanity.isOpenFamily_tube T).1,
      fun i t w => T.apply_arg_exp i t w⟩
  · rw [← h, ← h]
    constructor
    · intro e
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hT.disjoint hij) ⟨_, rfl⟩ ⟨_, e.symm⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((hT.isOpenEmbedding i).injective e)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
      exact ⟨rfl, h4, k, by linear_combination hk⟩
    · rintro ⟨rfl, rfl, k, hk⟩
      rw [show Circle.exp s = Circle.exp t from Circle.exp_eq_exp.2 ⟨k, by linear_combination hk⟩]

/-- The solid torus of revolution `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)` in three-space.
-/
theorem isSolidTori_revolution :
    IsSolidTori fun (_ : Fin 1) (p : ℝ × ℂ) =>
      (!₂[Real.exp p.2.re * Real.cos p.1, Real.exp p.2.re * Real.sin p.1, p.2.im] :
        EuclideanSpace ℝ (Fin 3)) :=
  ⟨Knot.unknot, ⟨fun _ => Knot.ExpTube.tubeFun, fun _ => Knot.ExpTube.contMDiff_tubeFun,
    fun _ => Knot.ExpTube.tubeFun_add_two_pi, fun _ => Knot.ExpTube.mfderiv_tubeFun_injective,
    fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, Knot.ExpTube.tubeFun_injective h⟩,
    fun _ => Knot.ExpTube.tubeFun_zero⟩, rfl⟩

/-- One solid torus taken twice is no pair of disjoint solid tori. -/
theorem not_isSolidTori_twice (f : ℝ × ℂ → M) : ¬ IsSolidTori fun _ : Fin 2 => f := by
  rintro ⟨L, T, h⟩
  have e : T 0 (0, 0) = T 1 (0, 0) :=
    (congrFun (congrFun h 0) (0, 0)).trans (congrFun (congrFun h 1) (0, 0)).symm
  exact absurd (T.injective e).1 (by decide)

/-- A solid torus whose core is run through twice is not parametrized. -/
theorem not_isSolidTori_double (f : ℝ × ℂ → M) (hf : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) :
    ¬ IsSolidTori fun (_ : Fin 1) (p : ℝ × ℂ) => f (2 * p.1, p.2) := by
  rintro ⟨L, T, h⟩
  have e : T 0 (Real.pi, 0) = T 0 (0, 0) := by
    refine (congrFun (congrFun h 0) (Real.pi, 0)).trans
      (Eq.trans ?_ (congrFun (congrFun h 0) (0, 0)).symm)
    simpa using hf 0 0
  obtain ⟨-, -, k, hk⟩ := T.injective e
  have h2 : (1 : ℝ) = k * 2 := by
    have h3 : (1 - k * 2 : ℝ) * Real.pi = 0 := by linear_combination hk
    have h4 := (mul_eq_zero.1 h3).resolve_right Real.pi_ne_zero
    linarith
  have h5 : (1 : ℤ) = k * 2 := by exact_mod_cast h2
  omega

/-! ### The links formed by the cores -/

/-- The tubular neighbourhoods of a link `L` are the systems of disjoint solid tori whose cores form
`L`. -/
theorem exists_tube_iff (L : Knot.Link (𝓡 3) M n) (ν : Fin n → ℝ × ℂ → M) :
    (∃ T : Knot.Tube L, T.toFun = ν) ↔ ∃ h : IsSolidTori ν, coreLink h = L := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨⟨L, T, rfl⟩, by ext i t; exact T.core i t⟩
  · rintro ⟨⟨K, T, rfl⟩, h⟩
    have e : K = L := by
      rw [← h]
      ext i t
      exact (T.core i t).symm
    subst e
    exact ⟨T, rfl⟩

/-- The core of the solid torus of revolution is the unit circle in the horizontal plane. -/
theorem coreLink_revolution (t : ℝ) :
    coreLink isSolidTori_revolution 0 t = !₂[Real.cos t, Real.sin t, 0] ∧
      coreLink isSolidTori_revolution = Knot.unknot := by
  have h : ∀ s : ℝ, coreLink isSolidTori_revolution 0 s = Knot.unknot 0 s := fun s =>
    Knot.ExpTube.tubeFun_zero s
  refine ⟨h t, ?_⟩
  ext i s k
  rw [Subsingleton.elim i 0]
  exact congrFun (congrArg WithLp.ofLp (h s)) k

/-- Every link of three-space is formed by the cores of disjoint solid tori. -/
theorem exists_coreLink_eq (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (ν : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (h : IsSolidTori ν), coreLink h = L := by
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  exact ⟨T.toFun, (exists_tube_iff L _).1 ⟨T, rfl⟩⟩

/-- Every link of the 3-sphere is formed by the cores of disjoint solid tori. -/
theorem exists_coreLink_eq_sphere
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (ν : Fin n → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : IsSolidTori ν),
      coreLink h = L := by
  obtain ⟨T, -⟩ := Knot.Tube.exists_closedTube_subset_sphere L isOpen_univ (Set.subset_univ _)
  exact ⟨T.toFun, (exists_tube_iff L _).1 ⟨T, rfl⟩⟩

/-- The complement of the link formed by the cores is the complement of the core circles
`S¹ × {0}` of the solid tori `S¹ × D²`. -/
theorem complement_coreLink [T2Space M] {ν : Fin n → ℝ × ℂ → M} (hν : IsSolidTori ν) :
    ((coreLink hν).complement : Set M) =
      SolidTori.coresComplement fun i (p : Circle × Metric.closedBall (0 : ℂ) 1) =>
        ν i (Complex.arg p.1, p.2) := by
  ext x
  rw [SetLike.mem_coe, (coreLink hν).mem_complement, SolidTori.coresComplement, Set.mem_compl_iff,
    Set.mem_iUnion]
  simp only [SolidTori.core, Set.mem_range, not_exists]
  refine forall_congr' fun i => ⟨fun h z hz => h _ hz, fun h t ht => h (Circle.exp t) ?_⟩
  rw [← ht]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  show coreLink hν i (Complex.arg (Circle.exp t)) = coreLink hν i t
  rw [hm]
  exact ((coreLink hν).periodic i).int_mul m t

end Published2.SurgeryTori.CoresSanity
