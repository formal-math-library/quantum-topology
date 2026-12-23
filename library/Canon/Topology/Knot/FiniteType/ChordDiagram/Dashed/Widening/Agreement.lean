import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed

noncomputable section

open JacobiDiagram (HalfEdge)
open JacobiDiagram

namespace JacobiAlgebra

variable (R : Type*) [CommRing R]

/-- The class in `A(φ)` of a vacuum diagram. -/
abbrev vacuumClass (D : JacobiDiagram (.twist 0) Empty) : JacobiAlgebra R Empty :=
  RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R D)

/-- Every half-edge of a vacuum diagram sits at a trivalent vertex. -/
theorem vacuum_isInner (e : HalfEdge (.twist 0) Empty) : e.isInner = true := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- The degree of a vacuum diagram is its number of half-edges divided by six. -/
theorem vacuum_degree (D : JacobiDiagram (.twist 0) Empty) : D.degree = D.ends.card / 6 := by
  have h1 : D.ends.filter (·.isInner) = D.ends :=
    Finset.filter_true_of_mem fun e _ => vacuum_isInner e
  have h2 : D.ends.filter (!·.isInner) = ∅ :=
    Finset.filter_false_of_mem fun e _ => by simp [vacuum_isInner e]
  rw [JacobiDiagram.degree, h1, h2, Finset.card_empty, add_zero, Nat.div_div_eq_div_mul]

/-- A renaming keeps the number of half-edges. -/
theorem card_ends_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have : D'.ends = D.ends.map σ.toEmbedding := by
    ext e
    rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
  rw [this, Finset.card_map]

/-- The graded class of a vacuum diagram `D` in `A(φ)[t]`: `D t^k`, `k` its number of
half-edges. -/
def gradedClass (D : JacobiDiagram (.twist 0) Empty) : Polynomial (JacobiAlgebra R Empty) :=
  Polynomial.C (vacuumClass R D) * Polynomial.X ^ D.ends.card

/-- The free algebra map of the graded classes on a combination of diagrams. -/
theorem lift_gradedClass_linearCombination (r : JacobiDiagram (.twist 0) Empty →₀ R) :
    FreeAlgebra.lift R (gradedClass R) (Finsupp.linearCombination R (FreeAlgebra.ι R) r) =
      Finsupp.linearCombination R (gradedClass R) r := by
  rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
  exact congrArg (fun f => Finsupp.linearCombination R f r)
    (funext fun D => FreeAlgebra.lift_ι_apply _ _)

/-- The difference of the graded classes of two diagrams with as many half-edges. -/
theorem gradedClass_sub {D D' : JacobiDiagram (.twist 0) Empty}
    (h : D'.ends.card = D.ends.card) : gradedClass R D - gradedClass R D' =
      Polynomial.C (vacuumClass R D - vacuumClass R D') * Polynomial.X ^ D.ends.card := by
  rw [gradedClass, gradedClass, h, Polynomial.C_sub, sub_mul]

/-- The sum of the graded classes of two diagrams with as many half-edges. -/
theorem gradedClass_add {D D' : JacobiDiagram (.twist 0) Empty}
    (h : D'.ends.card = D.ends.card) : gradedClass R D + gradedClass R D' =
      Polynomial.C (vacuumClass R D + vacuumClass R D') * Polynomial.X ^ D.ends.card := by
  rw [gradedClass, gradedClass, h, Polynomial.C_add, add_mul]

/-- The graded classes respect the relations presenting `A(φ)`. -/
theorem gradedClass_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) Empty)}
    (h : AlgRel R Empty x y) :
    FreeAlgebra.lift R (gradedClass R) x = FreeAlgebra.lift R (gradedClass R) y := by
  cases h with
  | @union D E F hu =>
    have hF : F.ends = D.ends ∪ E.ends := by
      ext e
      rw [Finset.mem_union]
      exact hu.2.1 e
    have hm : vacuumClass R D * vacuumClass R E = vacuumClass R F := by
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel R (AlgRel.union hu)
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      gradedClass, gradedClass, gradedClass, ← hm, hF, Finset.card_union_of_disjoint hu.1,
      pow_add, Polynomial.C_mul]
    exact (mul_mul_mul_comm _ _ _ _).symm
  | @empty D hD =>
    have hm : vacuumClass R D = 1 :=
      (RingQuot.mkAlgHom_rel R (AlgRel.empty (R := R) hD)).trans (map_one _)
    rw [FreeAlgebra.lift_ι_apply, map_one, gradedClass, hm, hD, Finset.card_empty, pow_zero,
      mul_one, Polynomial.C_1]
  | @relator r hr =>
    have h0 := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := Empty) hr)
    rw [map_zero, lift_gradedClass_linearCombination]
    rw [map_zero] at h0
    cases hr with
    | @iso D D' h =>
      obtain ⟨σ, hσ, -⟩ := h
      simp only [map_sub, Finsupp.linearCombination_single, one_smul] at h0 ⊢
      have h0' : vacuumClass R D - vacuumClass R D' = 0 := h0
      rw [gradedClass_sub R (card_ends_of_isRelabel hσ), h0', Polynomial.C_0, zero_mul]
    | @as D D' _ h =>
      obtain ⟨v, -, hσ⟩ := h
      simp only [map_add, Finsupp.linearCombination_single, one_smul] at h0 ⊢
      have h0' : vacuumClass R D + vacuumClass R D' = 0 := h0
      rw [gradedClass_add R (card_ends_of_isRelabel hσ), h0', Polynomial.C_0, zero_mul]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨u, w, -, -, h12, h23⟩ := h
      simp only [map_add, Finsupp.linearCombination_single, one_smul] at h0 ⊢
      have h0' : vacuumClass R D₁ + vacuumClass R D₂ + vacuumClass R D₃ = 0 := h0
      have hc : D₃.ends.card = D₁.ends.card :=
        (card_ends_of_isRelabel h23).trans (card_ends_of_isRelabel h12)
      rw [gradedClass_add R (card_ends_of_isRelabel h12), gradedClass, hc, ← add_mul,
        ← Polynomial.C_add, h0', Polynomial.C_0, zero_mul]
    | @stu S T U h =>
      obtain ⟨v, j, -⟩ := h
      exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- The grading of `A(φ)`: the algebra map `A(φ) → A(φ)[t]` sending a diagram `D` to `D t^k`,
`k` its number of half-edges (a relator is a combination of diagrams with as many half-edges, and
a disjoint union adds them). -/
def vacuumGrading : JacobiAlgebra R Empty →ₐ[R] Polynomial (JacobiAlgebra R Empty) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (gradedClass R), fun _ _ h => gradedClass_rel R h⟩

/-- The grading sends a diagram `D` to `D t^k`, `k` its number of half-edges. -/
theorem vacuumGrading_vacuumClass (D : JacobiDiagram (.twist 0) Empty) :
    vacuumGrading R (vacuumClass R D) =
      Polynomial.C (vacuumClass R D) * Polynomial.X ^ D.ends.card := by
  rw [vacuumGrading, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, gradedClass]

/-- The grading of an element of `D_{≥n}` is divisible by `t^{6n}`. -/
theorem degreeIdeal_le_comap_vacuumGrading (n : ℕ) :
    degreeIdeal R Empty n ≤
      (Ideal.span {Polynomial.X ^ (6 * n)}).comap (vacuumGrading R) := by
  rw [degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  change n ≤ D.degree at hD
  rw [vacuum_degree] at hD
  rw [SetLike.mem_coe, Ideal.mem_comap, vacuumGrading_vacuumClass, Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

/-- The sum of the coefficients of `t^j`, `j < m`. -/
def lowCoeffSum (m : ℕ) : Polynomial (JacobiAlgebra R Empty) →ₗ[R] JacobiAlgebra R Empty :=
  ∑ j ∈ Finset.range m, (Polynomial.lcoeff (JacobiAlgebra R Empty) j).restrictScalars R

/-- The low coefficient sum of `a t^k` is `a` when `k < m`, else `0`. -/
theorem lowCoeffSum_C_mul_X_pow (m k : ℕ) (a : JacobiAlgebra R Empty) :
    lowCoeffSum R m (Polynomial.C a * Polynomial.X ^ k) = if k < m then a else 0 := by
  simp [lowCoeffSum, Finset.sum_ite_eq']

/-- The low coefficient sum of a multiple of `t^m` is `0`. -/
theorem lowCoeffSum_eq_zero (m : ℕ) {p : Polynomial (JacobiAlgebra R Empty)}
    (hp : Polynomial.X ^ m ∣ p) : lowCoeffSum R m p = 0 := by
  rw [Polynomial.X_pow_dvd_iff] at hp
  rw [lowCoeffSum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j hj => hp j (Finset.mem_range.1 hj)

/-- `A(φ)^conn_{≥n}`: the span in `A(φ)` of the connected vacuum diagrams of degree at least `n`,
the `n`-th step of the degree filtration of `A(φ)^conn`. It is defined as the span of the classes
of the vacuum diagrams that are connected and have degree at least `n`.
See more: le-murakami-ohtsuki, §4.3, unnumbered. -/
def connectedFiltration (n : ℕ) : Submodule R (JacobiAlgebra R Empty) :=
  Submodule.span R (vacuumClass R '' {D | D.IsConnectedVacuum ∧ n ≤ D.degree})

/-- `A(φ)^conn ∩ D_{≥n}` is the span of the connected diagrams of degree at least `n`. -/
theorem connectedPart_inf_degreeIdeal (n : ℕ) :
    connectedPart R ⊓ (degreeIdeal R Empty n).restrictScalars R = connectedFiltration R n := by
  classical
  apply le_antisymm
  · rintro x ⟨hxC, hxI⟩
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hxC
    have hI : lowCoeffSum R (6 * n) (vacuumGrading R
        (Finsupp.linearCombination R (vacuumClass R) l)) = 0 :=
      lowCoeffSum_eq_zero R _ (Ideal.mem_span_singleton.1
        (Ideal.mem_comap.1 (degreeIdeal_le_comap_vacuumGrading R n hxI)))
    have hlow : ∀ l' : JacobiDiagram (.twist 0) Empty →₀ R,
        lowCoeffSum R (6 * n) (vacuumGrading R (Finsupp.linearCombination R (vacuumClass R) l')) =
          Finsupp.linearCombination R (vacuumClass R)
            (l'.filter fun D => D.ends.card < 6 * n) := by
      intro l'
      induction l' using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, Finsupp.filter_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, Finsupp.filter_add, map_add]
      | single D c =>
        rw [Finsupp.linearCombination_single, map_smul, map_smul, vacuumGrading_vacuumClass,
          lowCoeffSum_C_mul_X_pow]
        by_cases hD : D.ends.card < 6 * n
        · rw [if_pos hD, Finsupp.filter_single_of_pos (fun D' : JacobiDiagram (.twist 0) Empty =>
            D'.ends.card < 6 * n) hD, Finsupp.linearCombination_single]
        · rw [if_neg hD, Finsupp.filter_single_of_neg (fun D' : JacobiDiagram (.twist 0) Empty =>
            D'.ends.card < 6 * n) hD, smul_zero, map_zero]
    rw [hlow] at hI
    rw [← Finsupp.filter_add_filter_not l fun D => D.ends.card < 6 * n, map_add, hI, zero_add]
    refine (Finsupp.mem_span_image_iff_linearCombination R).2 ⟨_, ?_, rfl⟩
    rw [Finsupp.mem_supported] at hl ⊢
    intro D hD
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hD
    refine ⟨hl hD.1, ?_⟩
    rw [vacuum_degree]
    omega
  · rw [connectedFiltration, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Submodule.subset_span ⟨D, hD.1, rfl⟩, Ideal.subset_span ⟨D, hD.2, rfl⟩⟩

/-- `x ∈ Â(φ)^conn` exactly when every truncation of `x` lies in the image of `A(φ)^conn`. -/
theorem mem_completedConnectedPart_iff (x : VacuumJacobiAlgebra R) :
    x ∈ completedConnectedPart R ↔ ∀ n, x.1 n ∈
      (connectedPart R).map (Ideal.Quotient.mkₐ R (degreeIdeal R Empty n)).toLinearMap := by
  simp [completedConnectedPart, Submodule.mem_pi]

/-- The steps `A_{≥n}` of the degree filtration decrease. -/
theorem degreeIdeal_antitone : Antitone (degreeIdeal R Empty) :=
  fun _ _ h => Ideal.span_mono (Set.image_mono fun _ hD => le_trans h hD)

/-- The inverse limit `lim_n A(φ)^conn / F n` of a decreasing filtration `F` of `A(φ)^conn`: the
compatible sequences. -/
def connectedLimit (F : ℕ → Submodule R (connectedPart R)) (hF : Antitone F) :
    Submodule R (∀ n, connectedPart R ⧸ F n) where
  carrier := {x | ∀ m n (h : m ≤ n), Submodule.factor (hF h) (x n) = x m}
  add_mem' hx hy m n h := by rw [Pi.add_apply, map_add, hx m n h, hy m n h, Pi.add_apply]
  zero_mem' m n h := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' r x hx m n h := by rw [Pi.smul_apply, map_smul, hx m n h, Pi.smul_apply]

/-- The map `A(φ)^conn / F n → A(φ) / D_{≥n}` induced by the inclusion, when `F n ⊆ D_{≥n}`. -/
def connectedTruncation (F : ℕ → Submodule R (connectedPart R))
    (hI : ∀ n, F n ≤ ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype)
    (n : ℕ) : (connectedPart R ⧸ F n) →ₗ[R] JacobiAlgebra R Empty ⧸ degreeIdeal R Empty n :=
  (F n).liftQ ((Ideal.Quotient.mkₐ R (degreeIdeal R Empty n)).toLinearMap ∘ₗ
    (connectedPart R).subtype) fun c hc => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hI n hc

/-- The induced map on a class. -/
theorem connectedTruncation_mk (F : ℕ → Submodule R (connectedPart R))
    (hI : ∀ n, F n ≤ ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype)
    (n : ℕ) (c : connectedPart R) :
    connectedTruncation R F hI n (Submodule.Quotient.mk c) =
      Ideal.Quotient.mk (degreeIdeal R Empty n) (c : JacobiAlgebra R Empty) := by
  rw [connectedTruncation, Submodule.liftQ_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.subtype_apply]

/-- The canonical map `lim_n A(φ)^conn / F n → Â(φ)`, degree by degree. -/
def connectedLimitMap (F : ℕ → Submodule R (connectedPart R)) (hF : Antitone F)
    (hI : ∀ n, F n ≤ ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype) :
    connectedLimit R F hF →ₗ[R] VacuumJacobiAlgebra R where
  toFun x := ⟨fun n => connectedTruncation R F hI n (x.1 n), fun m n h => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    have hm : Submodule.factor (hF h) (Submodule.mkQ _ c) = x.1 m := by
      rw [Submodule.mkQ_apply, hc]
      exact x.2 m n h
    rw [Submodule.factor_mk, Submodule.mkQ_apply] at hm
    change Ideal.Quotient.factor _ (connectedTruncation R F hI n (x.1 n)) =
      connectedTruncation R F hI m (x.1 m)
    rw [← hc, ← hm, connectedTruncation_mk, connectedTruncation_mk, Ideal.Quotient.factor_mk]⟩
  map_add' x y := Subtype.ext <| funext fun n => map_add (connectedTruncation R F hI n) _ _
  map_smul' r x := Subtype.ext <| funext fun n => map_smul (connectedTruncation R F hI n) r _

/-- The canonical map sends `x` to the sequence of the images of its terms. -/
theorem connectedLimitMap_apply (F : ℕ → Submodule R (connectedPart R)) (hF : Antitone F)
    (hI : ∀ n, F n ≤ ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype)
    (x : connectedLimit R F hF) (n : ℕ) :
    (connectedLimitMap R F hF hI x).1 n = connectedTruncation R F hI n (x.1 n) := rfl

/-- When `F n = A(φ)^conn ∩ D_{≥n}`, the canonical map `lim_n A(φ)^conn / F n → Â(φ)` is
injective, with image `completedConnectedPart`. -/
theorem connectedLimitMap_injective_range (F : ℕ → Submodule R (connectedPart R))
    (hF : Antitone F)
    (hI : ∀ n, F n ≤ ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype)
    (hI' : ∀ n, ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype ≤ F n) :
    Function.Injective (connectedLimitMap R F hF hI) ∧
      LinearMap.range (connectedLimitMap R F hF hI) = completedConnectedPart R := by
  refine ⟨fun x y hxy => Subtype.ext <| funext fun n => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
    have h := congrArg (fun z : VacuumJacobiAlgebra R => z.1 n) hxy
    simp only [connectedLimitMap_apply] at h
    rw [← hc, ← hd, connectedTruncation_mk, connectedTruncation_mk, Ideal.Quotient.eq] at h
    rw [← hc, ← hd, Submodule.Quotient.eq]
    exact hI' n h
  · ext y
    rw [mem_completedConnectedPart_iff]
    constructor
    · rintro ⟨x, rfl⟩ n
      obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
      rw [connectedLimitMap_apply, ← hc, connectedTruncation_mk]
      exact ⟨c.1, c.2, rfl⟩
    · intro hy
      choose c hc hcy using hy
      have hcomp : ∀ m n (h : m ≤ n), Submodule.factor (hF h)
          (Submodule.Quotient.mk ⟨c n, hc n⟩ : connectedPart R ⧸ F n) =
            Submodule.Quotient.mk ⟨c m, hc m⟩ := fun m n h => by
        refine (Submodule.factor_mk (hF h) _).trans ?_
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
        apply hI' m
        have hy := y.2 m n h
        rw [← hcy n, ← hcy m, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factor_mk,
          Ideal.Quotient.eq] at hy
        exact hy
      refine ⟨⟨fun n => Submodule.Quotient.mk ⟨c n, hc n⟩, hcomp⟩,
        Subtype.ext <| funext fun n => ?_⟩
      rw [connectedLimitMap_apply, connectedTruncation_mk, ← hcy n, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk]

/-- The printed filtration of `A(φ)^conn`, `A(φ)^conn_{≥n}` pulled back to `A(φ)^conn`. -/
def printedFiltration (n : ℕ) : Submodule R (connectedPart R) :=
  (connectedFiltration R n).comap (connectedPart R).subtype

/-- The printed filtration decreases. -/
theorem printedFiltration_antitone : Antitone (printedFiltration R) :=
  fun _ _ h => Submodule.comap_mono (Submodule.span_mono
    (Set.image_mono fun _ hD => ⟨hD.1, le_trans h hD.2⟩))

/-- The printed filtration is `A(φ)^conn ∩ D_{≥n}`, pulled back to `A(φ)^conn`. -/
theorem printedFiltration_eq (n : ℕ) : printedFiltration R n =
    ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype := by
  ext c
  rw [printedFiltration, Submodule.mem_comap, Submodule.mem_comap,
    ← connectedPart_inf_degreeIdeal, Submodule.mem_inf]
  exact ⟨And.right, fun h => ⟨c.2, h⟩⟩

/-- The canonical map `lim_n A(φ)^conn / A(φ)^conn_{≥n} → Â(φ)`. -/
def printedCompletionMap :
    connectedLimit R (printedFiltration R) (printedFiltration_antitone R) →ₗ[R]
      VacuumJacobiAlgebra R :=
  connectedLimitMap R _ _ fun n => (printedFiltration_eq R n).le

/-- `Â(φ)^conn` as printed: the completion of `A(φ)^conn` with respect to the degree, as the
subspace of `Â(φ)` that it becomes. It is defined as the range of `printedCompletionMap`.
See more: le-murakami-ohtsuki, §4.3, unnumbered. -/
def printedCompletedConnectedPart : Submodule R (VacuumJacobiAlgebra R) :=
  LinearMap.range (printedCompletionMap R)

/-- The canonical map `lim_n A(φ)^conn / A(φ)^conn_{≥n} → Â(φ)` is injective with image
`completedConnectedPart`. -/
theorem printedCompletionMap_injective_range :
    Function.Injective (printedCompletionMap R) ∧
      LinearMap.range (printedCompletionMap R) = completedConnectedPart R :=
  connectedLimitMap_injective_range R _ _ _ fun n => (printedFiltration_eq R n).ge

/-- `completedConnectedPart` is the printed `Â(φ)^conn`. -/
theorem completedConnectedPart_eq_printed :
    completedConnectedPart R = printedCompletedConnectedPart R :=
  (printedCompletionMap_injective_range R).2.symm

/-- The filtration `A(φ)^conn ∩ D_{≥n}` of `A(φ)^conn`, pulled back to `A(φ)^conn`. -/
def interFiltration (n : ℕ) : Submodule R (connectedPart R) :=
  (connectedPart R ⊓ (degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype

/-- The filtration `A(φ)^conn ∩ D_{≥n}` decreases. -/
theorem interFiltration_antitone : Antitone (interFiltration R) :=
  fun _ _ h => Submodule.comap_mono (inf_le_inf_left _ fun _ hx => degreeIdeal_antitone R h hx)

/-- The filtration `A(φ)^conn ∩ D_{≥n}` is `D_{≥n}` pulled back to `A(φ)^conn`. -/
theorem interFiltration_eq (n : ℕ) : interFiltration R n =
    ((degreeIdeal R Empty n).restrictScalars R).comap (connectedPart R).subtype := by
  ext c
  rw [interFiltration, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
  exact ⟨And.right, fun h => ⟨c.2, h⟩⟩

/-- The canonical map `lim_n A(φ)^conn / (A(φ)^conn ∩ D_{≥n}) → Â(φ)` is injective with image
`completedConnectedPart`. -/
theorem interCompletionMap_injective_range :
    Function.Injective (connectedLimitMap R (interFiltration R) (interFiltration_antitone R)
        fun n => (interFiltration_eq R n).le) ∧
      LinearMap.range (connectedLimitMap R (interFiltration R) (interFiltration_antitone R)
        fun n => (interFiltration_eq R n).le) = completedConnectedPart R :=
  connectedLimitMap_injective_range R _ _ _ fun n => (interFiltration_eq R n).ge

end JacobiAlgebra
