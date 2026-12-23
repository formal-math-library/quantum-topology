import Canon.Subfactor.TowerGNS
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Unitary
import Canon.Lemmas.Subfactor.BoundedSequences
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the GNS representation of a tower

* The GNS representation that Mathlib constructs for a positive form on a C*-algebra is one.
* It is unique up to a unitary, its forms are positive and agree along the tower, and a faithful
  form has a faithful representation.
* Functions on two points along the tower of the exchange of the points, along a tower whose maps
  are not injective and along the tower that grows from the scalars to them, and the matrices of
  size two with a vector state.
* Bounded sequences with a weighted sum, which act on the square-summable ones: the vectors of the
  algebra are dense and do not fill the space.
* A vector that is not cyclic, representations that do not agree along the tower and a form that
  is not positive have no such representation.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal

namespace Subfactor

namespace TowerGNSSanity

section general

variable {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
  {j : ∀ n, A n →ₐ[ℂ] A (n + 1)} {st : ∀ n, A n → A n} {f : ∀ n, A n →ₗ[ℂ] ℂ}
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : ∀ n, A n →ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ρ : ∀ n, A n →ₐ[ℂ] (K →L[ℂ] K)} {Ξ : K}

/-- The inner product of two vectors of one level is the form at the product with the adjoint. -/
theorem inner_apply (h : IsTowerGNS j st f π Ω) (n : ℕ) (a b : A n) :
    ⟪π n a Ω, π n b Ω⟫_ℂ = f n (st n a * b) := by
  rw [← h.inner_eq, map_mul, h.map_adjoint, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right (π n a) Ω (π n b Ω)).symm

/-- The forms are positive and agree along the tower. -/
theorem form_positive (h : IsTowerGNS j st f π Ω) (n : ℕ) (a : A n) :
    f n (st n a * a) = (‖π n a Ω‖ : ℂ) ^ 2 ∧ f (n + 1) (j n a) = f n a := by
  constructor
  · rw [← inner_apply h, inner_self_eq_norm_sq_to_K]
    rfl
  · rw [← h.inner_eq, h.compat, h.inner_eq]

/-- A faithful form has a faithful representation. -/
theorem injective_of_faithful (h : IsTowerGNS j st f π Ω) (n : ℕ)
    (hf : ∀ a, f n (st n a * a) = 0 → a = 0) : Function.Injective (π n) := by
  refine (injective_iff_map_eq_zero (π n)).2 fun a ha => hf a ?_
  rw [(form_positive h n a).1, ha]
  simp

/-- An element of a level is seen at every higher level by both representations. -/
theorem exists_lift (h : IsTowerGNS j st f π Ω) (h' : IsTowerGNS j st f ρ Ξ) {m N : ℕ}
    (hmN : m ≤ N) (a : A m) : ∃ b : A N, π N b = π m a ∧ ρ N b = ρ m a := by
  induction hmN with
  | refl => exact ⟨a, rfl, rfl⟩
  | step _ ih =>
    obtain ⟨b, hb, hb'⟩ := ih
    exact ⟨j _ b, (h.compat _ _).trans hb, (h'.compat _ _).trans hb'⟩

/-- Two GNS representations of one tower are carried to each other by a unitary that takes the
one cyclic vector to the other. -/
theorem exists_unitary (h : IsTowerGNS j st f π Ω) (h' : IsTowerGNS j st f ρ Ξ) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U Ω = Ξ ∧ ∀ n a v, U (π n a v) = ρ n a (U v) := by
  have hv : (Submodule.span ℂ (Set.range fun p : Σ n, A n => π p.1 p.2 Ω)).topologicalClosure =
      ⊤ := by
    convert h.cyclic using 4
    ext v
    simp [Sigma.exists, eq_comm]
  have hw : (Submodule.span ℂ (Set.range fun p : Σ n, A n => ρ p.1 p.2 Ξ)).topologicalClosure =
      ⊤ := by
    convert h'.cyclic using 4
    ext v
    simp [Sigma.exists, eq_comm]
  obtain ⟨U, hU⟩ := StarFamily.exists_linearIsometryEquiv_of_inner_eq hv hw fun p q => by
    obtain ⟨a, ha, ha'⟩ := exists_lift h h' (le_max_left p.1 q.1) p.2
    obtain ⟨b, hb, hb'⟩ := exists_lift h h' (le_max_right p.1 q.1) q.2
    rw [← ha, ← hb, ← ha', ← hb', inner_apply h, inner_apply h']
  refine ⟨U, by simpa using hU ⟨0, 1⟩, fun n a v => ?_⟩
  have he : U.toContinuousLinearEquiv.toContinuousLinearMap.comp (π n a) =
      (ρ n a).comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hv) ?_
    rintro _ ⟨⟨m, b⟩, rfl⟩
    obtain ⟨a', ha, ha'⟩ := exists_lift h h' (le_max_left n m) a
    obtain ⟨b', hb, hb'⟩ := exists_lift h h' (le_max_right n m) b
    change U (π n a (π m b Ω)) = ρ n a (U (π m b Ω))
    rw [hU ⟨m, b⟩, ← ha, ← ha', ← hb, ← hb']
    simpa [map_mul] using hU ⟨max n m, a' * b'⟩
  exact congr($he v)

end general

/-- The GNS representation that Mathlib constructs from a positive form on a C*-algebra, with the
class of the unit, is the GNS representation of the constant tower. -/
theorem isTowerGNS_gnsStarAlgHom {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : B →ₚ[ℂ] ℂ) :
    IsTowerGNS (A := fun _ => B) (fun _ => AlgHom.id ℂ B) (fun _ => star)
      (fun _ => φ.toLinearMap) (fun _ => φ.gnsStarAlgHom.toAlgHom)
      ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS) := by
  have hval : ∀ a : B, φ.gnsNonUnitalStarAlgHom a ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS) =
      ((φ.toPreGNS a : φ.PreGNS) : φ.GNS) := fun a => by
    simp
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun _ _ => rfl, fun _ _ => rfl, fun _ a => map_star φ.gnsStarAlgHom a,
    fun _ a => ?_, ?_⟩
  · change ⟪_, φ.gnsNonUnitalStarAlgHom a _⟫_ℂ = _
    rw [hval, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp
  · rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    refine UniformSpace.Completion.denseRange_coe.mono ?_
    rintro _ ⟨v, rfl⟩
    refine Submodule.subset_span ⟨0, φ.ofPreGNS v, ?_⟩
    change _ = φ.gnsNonUnitalStarAlgHom _ _
    rw [hval]
    rfl

/-- The functions on two points. -/
abbrev P : Type := Fin 2 → ℂ

/-- The plane. -/
abbrev E : Type := EuclideanSpace ℂ (Fin 2)

/-- The exchange of the two points. -/
def swap : P →ₐ[ℂ] P :=
  AlgHom.pi fun i => Pi.evalAlgHom ℂ (fun _ => ℂ) (1 - i)

/-- A function acts by multiplication. -/
def diag : P →ₐ[ℂ] (E →L[ℂ] E) :=
  AlgHom.comp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom
    (Matrix.diagonalAlgHom ℂ)

/-- The representation of level `n` of the tower of the exchange. -/
def act (n : ℕ) : P →ₐ[ℂ] (E →L[ℂ] E) :=
  if Even n then diag else diag.comp swap

/-- The sum of the two values. -/
def total : P →ₗ[ℂ] ℂ :=
  (LinearMap.proj 0 : P →ₗ[ℂ] ℂ) + LinearMap.proj 1

/-- The constant function as a vector. -/
def ones : E := !₂[1, 1]

/-- The multiplication in coordinates. -/
theorem diag_apply (a : P) (v : E) (i : Fin 2) : diag a v i = a i * v i := by
  simp [diag, Matrix.mulVec_diagonal]

/-- The multiplication by the conjugate is the adjoint. -/
theorem diag_star (a : P) : diag (star a) = star (diag a) := by
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (star a)) =
    star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal a))
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- Functions on two points along the exchange, with the sum for the form: multiplication on the
plane, exchanged at the odd levels, with the constant function as the vector. -/
theorem isTowerGNS_swap :
    IsTowerGNS (A := fun _ => P) (fun _ => swap) (fun _ => star) (fun _ => total) act ones := by
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun _ a => funext fun i => rfl, fun n a => ?_, fun n a => ?_,
    fun n a => ?_, ?_⟩
  · by_cases hn : Even n
    · have hn' : ¬Even (n + 1) := by simp [Nat.even_add_one, hn]
      simp only [act, if_pos hn, if_neg hn', AlgHom.comp_apply]
      congr 1
      ext i
      fin_cases i <;> rfl
    · have hn' : Even (n + 1) := by simp [Nat.even_add_one, hn]
      simp only [act, if_pos hn', if_neg hn, AlgHom.comp_apply]
  · by_cases hn : Even n <;> simp only [act, hn, if_true, if_false, AlgHom.comp_apply]
    · exact diag_star a
    · exact diag_star (swap a)
  · by_cases hn : Even n <;>
      simp [act, hn, total, ones, swap, PiLp.inner_apply, Fin.sum_univ_two, diag_apply]
    ring
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    ext i
    have h := (Submodule.mem_orthogonal _ v).1 hv (act 0 (Pi.single i 1) ones)
      (Submodule.subset_span ⟨0, _, rfl⟩)
    fin_cases i <;>
      simpa [act, ones, PiLp.inner_apply, Fin.sum_univ_two, diag_apply] using h

/-- The maps of a tower need not be injective: here they replace a function on two points by the
constant function with its first value, which is also the form. -/
theorem isTowerGNS_constants :
    IsTowerGNS (A := fun _ => P)
      (fun _ => (Algebra.ofId ℂ P).comp (Pi.evalAlgHom ℂ (fun _ => ℂ) 0)) (fun _ => star)
      (fun _ => LinearMap.proj 0)
      (fun _ => (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (Pi.evalAlgHom ℂ (fun _ => ℂ) 0)) (1 : ℂ) := by
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun _ a => funext fun _ => rfl, fun _ _ => rfl,
    fun _ a => algebraMap_star_comm (a 0), fun _ a => ?_, ?_⟩
  · simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  · refine (Submodule.topologicalClosure_eq_top_iff).2 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    simpa using (Submodule.mem_orthogonal _ v).1 hv 1 (Submodule.subset_span ⟨0, 1, by simp⟩)

/-- The value at the first point has the multiplication with the first basis vector as a
representation with the right vector state, but that vector is not cyclic. -/
theorem not_isTowerGNS_noncyclic :
    ¬IsTowerGNS (A := fun _ => P) (fun _ => AlgHom.id ℂ P) (fun _ => star)
      (fun _ => (LinearMap.proj 0 : P →ₗ[ℂ] ℂ)) (fun _ => diag) (!₂[1, 0] : E) := by
  intro h
  have h1 := h.cyclic
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at h1
  have h2 := h1 (!₂[0, 1] : E) (by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, a, rfl⟩ := hx
      simp [PiLp.inner_apply, Fin.sum_univ_two, diag_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero])
  simpa using congrArg (fun v : E => v 1) h2

/-- The same multiplication at every level does not follow the exchange. -/
theorem not_isTowerGNS_constant :
    ¬IsTowerGNS (A := fun _ => P) (fun _ => swap) (fun _ => star) (fun _ => total)
      (fun _ => diag) ones := by
  intro h
  have h1 := congr($(h.compat 0 (Pi.single 0 1)) ones 0)
  simp [diag_apply, swap, ones] at h1

/-- A form that is not positive has no GNS representation. -/
theorem not_isTowerGNS_signed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : ℕ → P →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) :
    ¬IsTowerGNS (A := fun _ => P) (fun _ => AlgHom.id ℂ P) (fun _ => star)
      (fun _ => (LinearMap.proj 0 : P →ₗ[ℂ] ℂ) - LinearMap.proj 1) π Ω := by
  intro h
  have h1 := (form_positive h 0 (Pi.single 1 1)).1
  simp only [LinearMap.sub_apply, LinearMap.proj_apply, Pi.mul_apply, Pi.star_apply] at h1
  have h2 := congrArg Complex.re h1
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h2
  simp at h2
  nlinarith [norm_nonneg (π 0 (Pi.single 1 1) Ω)]

/-- The matrices of size two with the state of the first basis vector act on the plane. -/
theorem isTowerGNS_matrix :
    IsTowerGNS (A := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (fun _ => AlgHom.id ℂ _) (fun _ => star)
      (fun _ => Matrix.entryLinearMap ℂ ℂ 0 0)
      (fun _ => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom)
      (EuclideanSpace.single 0 1) := by
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun _ _ => rfl, fun _ _ => rfl,
    fun _ a => map_star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) a, fun _ a => ?_, ?_⟩
  · simp [EuclideanSpace.inner_single_left]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    ext i
    have h := (Submodule.mem_orthogonal _ v).1 hv
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single i 0 1)
        (EuclideanSpace.single 0 1)) (Submodule.subset_span ⟨0, _, rfl⟩)
    fin_cases i <;> simpa [PiLp.inner_apply, Fin.sum_univ_two] using h

/-- The identity of the matrices is not an involution that goes to adjoints. -/
theorem not_isTowerGNS_id_involution :
    ¬IsTowerGNS (A := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (fun _ => AlgHom.id ℂ _) (fun _ => id)
      (fun _ => Matrix.entryLinearMap ℂ ℂ 0 0)
      (fun _ => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom)
      (EuclideanSpace.single 0 1) := by
  intro h
  have h1 := h.map_adjoint 0 (Matrix.single 0 1 1)
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single 0 1 1) =
    star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single 0 1 1)) at h1
  rw [← map_star, EmbeddingLike.apply_eq_iff_eq] at h1
  simpa [Matrix.star_eq_conjTranspose] using congr($h1 0 1)

/-- The entrywise conjugate on the second factor of the scalars times the matrices is additive,
conjugate-linear and involutive, and is sent to adjoints by the projection on the scalars, but it
keeps the order of products: it makes no `*`-algebra, so this is no GNS representation. -/
theorem not_isTowerGNS_entrywise :
    ¬IsTowerGNS (A := fun _ => ℂ × Matrix (Fin 2) (Fin 2) ℂ) (fun _ => AlgHom.id ℂ _)
      (fun _ a => (conj a.1, a.2.map conj))
      (fun _ => LinearMap.fst ℂ ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ => (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (AlgHom.fst ℂ ℂ (Matrix (Fin 2) (Fin 2) ℂ)))
      1 := by
  intro h
  have h1 := congrArg Prod.snd
    (h.st_mul 0 (0, Matrix.single 0 1 1) (0, Matrix.single 1 0 1))
  have h2 := congr($h1 0 0)
  simp at h2

/-- On a second factor that the projection does not see the involution must still conjugate the
scalars. -/
theorem not_isTowerGNS_linear :
    ¬IsTowerGNS (A := fun _ => ℂ × ℂ) (fun _ => AlgHom.id ℂ _) (fun _ a => (conj a.1, a.2))
      (fun _ => LinearMap.fst ℂ ℂ ℂ)
      (fun _ => (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (AlgHom.fst ℂ ℂ ℂ)) 1 := by
  intro h
  have h1 := congrArg (fun z : ℂ × ℂ => z.2.im) (h.st_add_smul 0 Complex.I 0 (0, 1))
  simp at h1
  norm_num at h1

/-- The map that conjugates the first of two scalars and forgets the second is conjugate-linear,
reverses products and goes to adjoints under the projection on the first, but its square is not
the identity. -/
theorem not_isTowerGNS_forgetful :
    ¬IsTowerGNS (A := fun _ => ℂ × ℂ) (fun _ => AlgHom.id ℂ _) (fun _ a => (conj a.1, 0))
      (fun _ => LinearMap.fst ℂ ℂ ℂ)
      (fun _ => (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (AlgHom.fst ℂ ℂ ℂ)) 1 := by
  intro h
  simpa using congrArg Prod.snd (h.st_st 0 (0, 1))

/-- The maps of the tower must respect the involutions, whatever the representations: here they
conjugate at the even levels and also exchange the two points at the odd ones. -/
theorem not_isTowerGNS_mixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : ℕ → P →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (f : P →ₗ[ℂ] ℂ) :
    ¬IsTowerGNS (A := fun _ => P) (fun _ => AlgHom.id ℂ P)
      (fun n a => if Even n then star a else swap (star a)) (fun _ => f) π Ω := by
  intro h
  have h1 := congr($(h.j_st 0 (Pi.single 0 1)) 0)
  simp [swap] at h1

/-- The functions on one point at level zero and on two points above it. -/
abbrev Growing (n : ℕ) : Type := Fin (min n 1 + 1) → ℂ

/-- The pull-back of functions along a map of points. -/
def pullback {m n : ℕ} (f : Fin m → Fin n) : (Fin n → ℂ) →ₐ[ℂ] (Fin m → ℂ) :=
  AlgHom.pi fun i => Pi.evalAlgHom ℂ (fun _ => ℂ) (f i)

/-- The map from the points of a level to those of level `n`. -/
def clamp (m n : ℕ) (i : Fin m) : Fin (min n 1 + 1) := ⟨min i.val (min n 1), by omega⟩

/-- The scalars inside the functions on two points, a tower that grows after level zero, with the
sum for the form: the constant function is cyclic for the union of the levels. -/
theorem isTowerGNS_growing :
    IsTowerGNS (A := Growing) (fun n => pullback (clamp (min (n + 1) 1 + 1) n))
      (fun _ => star) (fun n => total.comp (pullback (clamp 2 n)).toLinearMap)
      (fun n => diag.comp (pullback (clamp 2 n))) ones := by
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun n a => funext fun i => rfl, fun n a => ?_, fun n a => ?_,
    fun n a => ?_, ?_⟩
  · simp only [AlgHom.comp_apply]
    congr 1
    ext i
    exact congrArg a (Fin.ext (by simp [clamp]))
  · simp only [AlgHom.comp_apply]
    rw [show pullback (clamp 2 n) (star a) = star (pullback (clamp 2 n) a) from funext fun i => rfl]
    exact diag_star _
  · simp [total, ones, PiLp.inner_apply, Fin.sum_univ_two, diag_apply]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    ext i
    have h := (Submodule.mem_orthogonal _ v).1 hv
      (diag.comp (pullback (clamp 2 1)) (Pi.single (clamp 2 1 i) 1) ones)
      (Submodule.subset_span ⟨1, _, rfl⟩)
    fin_cases i <;>
      simpa [pullback, clamp, ones, PiLp.inner_apply, Fin.sum_univ_two, diag_apply] using h

/-- In that tower the constant function is not cyclic for level zero, whose vectors are its
multiples. -/
theorem levelZero_not_cyclic :
    (Submodule.span ℂ {v : E | ∃ a, v = diag.comp (pullback (clamp 2 0)) a ones}).topologicalClosure
      ≠ ⊤ := by
  intro h
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at h
  have h2 := h (!₂[1, -1] : E) (by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      simp [PiLp.inner_apply, Fin.sum_univ_two, diag_apply, pullback, clamp, ones]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero])
  simpa using congrArg (fun v : E => v 0) h2

open BoundedSequences in
/-- The bounded sequences with the sum weighted by the powers of one quarter: multiplication on the
square-summable sequences, with the powers of one half as the vector. The span of the vectors of the
algebra is dense; by `BoundedSequences.span_ne_top` it is not all. -/
theorem isTowerGNS_sequences :
    IsTowerGNS (A := fun _ => Bounded) (fun _ => AlgHom.id ℂ _) (fun _ => star)
      (fun _ => weighted) (fun _ => mul) halves := by
  refine ⟨fun _ c a b => by simp [star_add, star_smul], fun _ a b => star_mul a b,
    fun _ a => star_star a, fun _ _ => rfl, fun _ _ => rfl, fun _ a => ?_, fun _ a => ?_, ?_⟩
  · refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    change w n * conj (conj (a n) * v n) = a n * w n * conj (v n)
    simp
    ring
  · rw [lp.inner_eq_tsum]
    refine Eq.trans (tsum_congr fun n => ?_) (lp.dualPairing_apply ..).symm
    change a n * (((1 / 2 : ℝ) : ℂ) ^ n) * conj (((1 / 2 : ℝ) : ℂ) ^ n) =
      a n * ((1 / 4 : ℝ) : ℂ) ^ n
    rw [map_pow, Complex.conj_ofReal, mul_assoc, ← mul_pow]
    norm_num
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    ext n
    have he (m : ℕ) : (lp.single ∞ n (2 ^ n) : Bounded) m * ((1 / 2 : ℝ) : ℂ) ^ m =
        (lp.single 2 n 1 : Square) m := by
      rcases eq_or_ne m n with rfl | hm
      · simp
      · simp [hm]
    have h := (Submodule.mem_orthogonal _ v).1 hv (mul (lp.single ∞ n (2 ^ n)) halves)
      (Submodule.subset_span ⟨0, _, rfl⟩)
    rw [show mul _ halves = lp.single 2 n 1 from lp.ext (funext he), lp.inner_single_left] at h
    simpa using h

end TowerGNSSanity

end Subfactor

end
