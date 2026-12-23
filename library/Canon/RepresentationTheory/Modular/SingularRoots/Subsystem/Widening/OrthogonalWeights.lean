import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem

open RootPairing

namespace OrthogonalWeightsWidening

/-- `ℤˣ = {1, -1}`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- The dot product on `ℤ²`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
def gl2Pair : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

/-- `gl2Pair x y = x₁ y₁ + x₂ y₂`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
lemma gl2Pair_apply (x y : ℤ × ℤ) : gl2Pair x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot product on `ℤ²` is a perfect pairing.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
lemma isPerfPair_gl2Pair : gl2Pair.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [gl2Pair_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [gl2Pair_apply, smul_eq_mul, smul_eq_mul]; ring

/-- `u ↦ (u, -u)`, `ℤˣ ↪ ℤ²`: the roots (and the coroots) `±(e₁ - e₂)`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
def gl2Emb : ℤˣ ↪ ℤ × ℤ :=
  ⟨fun u => ((u : ℤ), -(u : ℤ)), fun _ _ h => Units.ext (congrArg Prod.fst h)⟩

/-- `gl2Emb u = (u, -u)`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
@[simp] lemma gl2Emb_apply (u : ℤˣ) : gl2Emb u = ((u : ℤ), -(u : ℤ)) := rfl

/-- The root datum of `GL₂`: `X = Y = ℤ²`, roots and coroots `±(e₁ - e₂)`, indexed by `ℤˣ`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
def gl2 : RootPairing ℤˣ ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := gl2Pair
  isPerfPair_toLinearMap := isPerfPair_gl2Pair
  root := gl2Emb
  coroot := gl2Emb
  root_coroot_two u := by
    rcases units_int_cases u with rfl | rfl <;> simp [gl2Pair_apply]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp [gl2Pair_apply]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp [gl2Pair_apply]

/-- The root `u = (u, -u)` of `gl2`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
lemma gl2_root (u : ℤˣ) : gl2.root u = ((u : ℤ), -(u : ℤ)) := rfl

/-- `⟨x, u^∨⟩ = x₁ u - x₂ u` in `gl2`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
lemma gl2_coroot' (u : ℤˣ) (x : ℤ × ℤ) : gl2.coroot' u x = x.1 * u + x.2 * (-(u : ℤ)) := rfl

/-- The instance, fact (1): for the root datum of `GL₂` and `L = {e₁ - e₂}`, `Λ_P`
is neither `0` nor everything: `e₁ + e₂ ∈ Λ_P` and `e₁ ∉ Λ_P`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_gl2_single :
    ((1, 1) : ℤ × ℤ) ∈ gl2.orthogonalWeights {1} ∧
      ((1, 0) : ℤ × ℤ) ∉ gl2.orthogonalWeights {1} := by
  simp only [RootPairing.orthogonalWeights, Submodule.mem_iInf, LinearMap.mem_ker,
    Set.mem_singleton_iff]
  constructor
  · rintro i rfl
    rw [gl2_coroot']
    norm_num
  · intro h
    have h1 := h 1 rfl
    rw [gl2_coroot'] at h1
    norm_num at h1

/-- The dropped assumption fails, fact (2): `L = {e₁ - e₂}` is, for no set `J` of roots, the set of
roots in the span of `J`: that set holds `-β` with `β`. So `L` is the root set of no Levi (a
standard Levi's roots are those in the span of a set of simple roots, and any Levi's roots are
those in their own span).
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4, unnumbered, p. 42 (pdf p. 42).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem single_ne_rootsInSpan (J : Set ℤˣ) :
    {i | gl2.root i ∈ Submodule.span ℤ (gl2.root '' J)} ≠ {1} := by
  intro h
  have h1 : (1 : ℤˣ) ∈ {i | gl2.root i ∈ Submodule.span ℤ (gl2.root '' J)} := by
    rw [h]; exact Set.mem_singleton 1
  have hneg : (-1 : ℤˣ) ∈ {i | gl2.root i ∈ Submodule.span ℤ (gl2.root '' J)} := by
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rw [show gl2.root (-1) = -gl2.root 1 by rw [gl2_root, gl2_root]; simp]
    exact Submodule.neg_mem _ h1
  rw [h, Set.mem_singleton_iff] at hneg
  exact absurd hneg (by decide)

end OrthogonalWeightsWidening
