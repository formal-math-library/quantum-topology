import Canon.Topology.Knot.FiniteType.Vassiliev

namespace VassilievAgreement

open LinearChordDiagram

/-- An endpoint below `2 * D.degree` is paired below `2 * D.degree`. -/
theorem pair_lt_of_degree_eq {D : LinearChordDiagram} {n : ℕ} (hD : D.degree = n) {i : ℕ}
    (hi : i < 2 * n) : D.pair i < 2 * n := by
  subst hD
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- The printed form of a linear chord diagram with `n` chords (Chmutov–Duzhin–Mostovoy,
Introduction to Vassiliev Knot Invariants, §4.7, p. 115: chords attached to an oriented line,
up to diffeomorphism of the line) read as the fixed-point-free involution of the `2n` endpoints
`0, …, 2n - 1` in order along the line, against `LinearChordDiagram`: restriction of `pair` to
the endpoints, with `pair` extended by the identity beyond `2n`. -/
def degreeEquivInvolutions (n : ℕ) :
    {D : LinearChordDiagram // D.degree = n} ≃
      {σ : Equiv.Perm (Fin (2 * n)) // Function.Involutive σ ∧ ∀ i, σ i ≠ i} where
  toFun D := ⟨⟨fun i => ⟨D.1.pair i, pair_lt_of_degree_eq D.2 i.2⟩,
      fun i => ⟨D.1.pair i, pair_lt_of_degree_eq D.2 i.2⟩,
      fun i => Fin.ext (D.1.pair_pair i), fun i => Fin.ext (D.1.pair_pair i)⟩,
    fun i => Fin.ext (D.1.pair_pair i), fun i h => by
      have h1 := (D.1.pair_eq_self i).1 (congrArg Fin.val h)
      have h2 := D.2
      omega⟩
  invFun σ := ⟨{
    degree := n
    pair := fun i => if h : i < 2 * n then (σ.1 ⟨i, h⟩ : ℕ) else i
    pair_pair := fun i => by
      by_cases h : i < 2 * n
      · have hσ : ∀ x, σ.1 (σ.1 x) = x := σ.2.1
        simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, hσ]
      · simp only [h, ↓reduceDIte]
    pair_eq_self := fun i => by
      by_cases h : i < 2 * n
      · rw [dif_pos h]
        have := σ.2.2 ⟨i, h⟩
        constructor
        · intro h'
          exact absurd (Fin.ext h') this
        · intro h'
          omega
      · rw [dif_neg h]
        exact ⟨fun _ => by omega, fun _ => rfl⟩ }, rfl⟩
  left_inv D := by
    obtain ⟨D, hD⟩ := D
    subst hD
    refine Subtype.ext (LinearChordDiagram.ext rfl (funext fun i => ?_))
    by_cases h : i < 2 * D.degree
    · show (if h' : i < 2 * D.degree then (D.pair i : ℕ) else i) = D.pair i
      rw [dif_pos h]
    · show (if h' : i < 2 * D.degree then (D.pair i : ℕ) else i) = D.pair i
      rw [dif_neg h]
      exact ((D.pair_eq_self i).2 (by omega)).symm
  right_inv σ := by
    refine Subtype.ext (Equiv.ext fun i => Fin.ext ?_)
    simp only [Equiv.coe_fn_mk, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- The other end of the pair of a perfect matching `M` that contains `i`. -/
noncomputable def matchingPartner {α : Type*} (M : Set (Sym2 α)) (hM : ∀ i, ∃! e, e ∈ M ∧ i ∈ e)
    (i : α) : α :=
  Sym2.Mem.other ((hM i).exists.choose_spec.2)

/-- The pair `{i, partner of i}` lies in the matching. -/
theorem mk_matchingPartner {α : Type*} (M : Set (Sym2 α)) (hM : ∀ i, ∃! e, e ∈ M ∧ i ∈ e)
    (i : α) : s(i, matchingPartner M hM i) ∈ M := by
  unfold matchingPartner
  rw [Sym2.other_spec]
  exact (hM i).exists.choose_spec.1

/-- The partner of `i` is the other point of any pair of the matching through `i`. -/
theorem matchingPartner_eq {α : Type*} (M : Set (Sym2 α)) (hM : ∀ i, ∃! e, e ∈ M ∧ i ∈ e)
    {i j : α} (h : s(i, j) ∈ M) : matchingPartner M hM i = j := by
  have e1 := (hM i).unique ⟨mk_matchingPartner M hM i, Sym2.mem_mk_left _ _⟩
    ⟨h, Sym2.mem_mk_left _ _⟩
  exact Sym2.congr_right.1 e1

/-- The pairs `{i, σ i}` of a fixed-point-free involution cover each point once. -/
theorem existsUnique_mem_range_mk {α : Type*}
    (σ : {σ : Equiv.Perm α // Function.Involutive σ ∧ ∀ i, σ i ≠ i}) (i : α) :
    ∃! e, e ∈ Set.range (fun i => s(i, σ.1 i)) ∧ i ∈ e := by
  refine ⟨s(i, σ.1 i), ⟨⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  have hσ : ∀ x, σ.1 (σ.1 x) = x := σ.2.1
  rcases Sym2.mem_iff.1 hj with rfl | rfl
  · rfl
  · rw [hσ j]
    exact Sym2.eq_swap

/-- Fixed-point-free involutions of a type against its perfect matchings (sets of unordered
pairs of distinct points, each point in exactly one pair): the chords of a linear chord diagram
as printed (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, p. 115)
are such pairs of endpoints. -/
noncomputable def involutionsEquivMatchings (α : Type*) :
    {σ : Equiv.Perm α // Function.Involutive σ ∧ ∀ i, σ i ≠ i} ≃
      {M : Set (Sym2 α) // (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ i, ∃! e, e ∈ M ∧ i ∈ e} where
  toFun σ := ⟨Set.range fun i => s(i, σ.1 i), by
      rintro _ ⟨i, rfl⟩ h
      exact σ.2.2 i (Sym2.mk_isDiag_iff.1 h).symm, existsUnique_mem_range_mk σ⟩
  invFun M := ⟨⟨matchingPartner M.1 M.2.2, matchingPartner M.1 M.2.2,
      fun i => matchingPartner_eq M.1 M.2.2 (by
        rw [Sym2.eq_swap]; exact mk_matchingPartner M.1 M.2.2 i),
      fun i => matchingPartner_eq M.1 M.2.2 (by
        rw [Sym2.eq_swap]; exact mk_matchingPartner M.1 M.2.2 i)⟩,
    fun i => matchingPartner_eq M.1 M.2.2 (by
        rw [Sym2.eq_swap]; exact mk_matchingPartner M.1 M.2.2 i),
    fun i h => M.2.1 _ (mk_matchingPartner M.1 M.2.2 i) (Sym2.mk_isDiag_iff.2 h.symm)⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun i => ?_)
    exact matchingPartner_eq _ (existsUnique_mem_range_mk σ) ⟨i, rfl⟩
  right_inv M := by
    refine Subtype.ext (Set.ext fun e => ⟨?_, fun he => ?_⟩)
    · rintro ⟨i, rfl⟩
      exact mk_matchingPartner M.1 M.2.2 i
    · induction e using Sym2.ind with
      | h a b => exact ⟨a, congrArg (fun x => s(a, x)) (matchingPartner_eq M.1 M.2.2 he)⟩

/-- `LinearChordDiagram` of degree `n` against the perfect matchings of `{0, …, 2n - 1}`, the
chords of the printed diagram (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot
Invariants, §4.7, p. 115) on its `2n` endpoints in order along the oriented line. -/
noncomputable def degreeEquivMatchings (n : ℕ) :
    {D : LinearChordDiagram // D.degree = n} ≃
      {M : Set (Sym2 (Fin (2 * n))) // (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ i, ∃! e, e ∈ M ∧ i ∈ e} :=
  (degreeEquivInvolutions n).trans (involutionsEquivMatchings _)

/-- `LinearChordDiagram` of degree `n` is in bijection with the fixed-point-free involutions of
`Fin (2n)` (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, p. 115):
the diagram's `pair` on its endpoints. -/
theorem nonempty_degreeEquivInvolutions (n : ℕ) :
    Nonempty ({D : LinearChordDiagram // D.degree = n} ≃
      {σ : Equiv.Perm (Fin (2 * n)) // Function.Involutive σ ∧ ∀ i, σ i ≠ i}) :=
  ⟨degreeEquivInvolutions n⟩

/-- `LinearChordDiagram` of degree `n` is in bijection with the perfect matchings of
`{0, …, 2n - 1}` (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7,
p. 115): a chord is an unordered pair of distinct endpoints. -/
theorem nonempty_degreeEquivMatchings (n : ℕ) :
    Nonempty ({D : LinearChordDiagram // D.degree = n} ≃
      {M : Set (Sym2 (Fin (2 * n))) // (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ i, ∃! e, e ∈ M ∧ i ∈ e}) :=
  ⟨degreeEquivMatchings n⟩

/-- Membership in `weightSystem F m`, unfolded. -/
theorem mem_weightSystem_iff {F : Type*} [CommRing F] {m : ℕ} {W : ChordDiagram → F} :
    W ∈ weightSystem F m ↔ (∀ C, C.degree ≠ m → W C = 0) ∧
      (∀ D : LinearChordDiagram, D.HasIsolatedChord → W (.mk D) = 0) ∧
      ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
        W (.mk D₂) + W (.mk D₄) = W (.mk D₁) + W (.mk D₃) :=
  Iff.rfl

/-- The printed `F`-valued weight systems of degree `m` (Bar-Natan, On the Vassiliev knot
invariants, Definition 1.6, p. 4; Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot
Invariants, Definition 4.1.3, p. 99): functions on the chord diagrams of degree `m` only,
    vanishing
on a diagram with an isolated chord (property (1)) and satisfying the 4T relation (property (2)),
each relation read as the module reads it. -/
def printedWeightSystem (F : Type*) [CommRing F] (m : ℕ) :
    Submodule F ({C : ChordDiagram // C.degree = m} → F) where
  carrier := {W | (∀ (D : LinearChordDiagram) (h : D.degree = m), D.HasIsolatedChord →
      W ⟨.mk D, h⟩ = 0) ∧
    ∀ D₁ D₂ D₃ D₄ (h : IsFourTerm D₁ D₂ D₃ D₄) (h₁ : D₁.degree = m),
      W ⟨.mk D₂, h.1.trans h₁⟩ + W ⟨.mk D₄, h.2.2.1.trans h₁⟩ =
        W ⟨.mk D₁, h₁⟩ + W ⟨.mk D₃, h.2.1.trans h₁⟩}
  add_mem' {W V} hW hV := ⟨fun D h hD => by
      simp only [Pi.add_apply, hW.1 D h hD, hV.1 D h hD, add_zero],
    fun D₁ D₂ D₃ D₄ h h₁ => by
      simp only [Pi.add_apply]
      linear_combination hW.2 D₁ D₂ D₃ D₄ h h₁ + hV.2 D₁ D₂ D₃ D₄ h h₁⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => by simp only [Pi.zero_apply, add_zero]⟩
  smul_mem' c W hW := ⟨fun D h hD => by
      simp only [Pi.smul_apply, hW.1 D h hD, smul_eq_mul, mul_zero],
    fun D₁ D₂ D₃ D₄ h h₁ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * hW.2 D₁ D₂ D₃ D₄ h h₁⟩

/-- Restriction to the diagrams of degree `m`, with inverse the extension by zero: the module's
`weightSystem F m` (functions on all chord diagrams vanishing off degree `m`) against the printed
weight systems of degree `m` (Bar-Natan, On the Vassiliev knot invariants, Definition 1.6, p. 4;
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 4.1.3, p. 99),
over any commutative ring `F`. -/
noncomputable def weightSystemEquivPrinted (F : Type*) [CommRing F] (m : ℕ) :
    weightSystem F m ≃ₗ[F] printedWeightSystem F m where
  toFun W := ⟨fun C => W.1 C.1, fun D _ hD => (mem_weightSystem_iff.1 W.2).2.1 D hD,
    fun D₁ D₂ D₃ D₄ h _ => (mem_weightSystem_iff.1 W.2).2.2 D₁ D₂ D₃ D₄ h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun V := ⟨fun C => if h : C.degree = m then V.1 ⟨C, h⟩ else 0, by
    refine mem_weightSystem_iff.2 ⟨fun C hC => dif_neg hC, fun D hD => ?_,
      fun D₁ D₂ D₃ D₄ h => ?_⟩
    · by_cases hm : D.degree = m
      · exact (dif_pos hm).trans (V.2.1 D hm hD)
      · exact dif_neg hm
    · by_cases hm : D₁.degree = m
      · have h2 : D₂.degree = m := h.1.trans hm
        have h3 : D₃.degree = m := h.2.1.trans hm
        have h4 : D₄.degree = m := h.2.2.1.trans hm
        show (if h' : D₂.degree = m then V.1 ⟨.mk D₂, h'⟩ else 0) +
            (if h' : D₄.degree = m then V.1 ⟨.mk D₄, h'⟩ else 0) =
          (if h' : D₁.degree = m then V.1 ⟨.mk D₁, h'⟩ else 0) +
            (if h' : D₃.degree = m then V.1 ⟨.mk D₃, h'⟩ else 0)
        rw [dif_pos h2, dif_pos h3, dif_pos h4, dif_pos hm]
        exact V.2.2 D₁ D₂ D₃ D₄ h hm
      · have h2 : ¬ D₂.degree = m := fun e => hm (h.1.symm.trans e)
        have h3 : ¬ D₃.degree = m := fun e => hm (h.2.1.symm.trans e)
        have h4 : ¬ D₄.degree = m := fun e => hm (h.2.2.1.symm.trans e)
        show (if h' : D₂.degree = m then V.1 ⟨.mk D₂, h'⟩ else 0) +
            (if h' : D₄.degree = m then V.1 ⟨.mk D₄, h'⟩ else 0) =
          (if h' : D₁.degree = m then V.1 ⟨.mk D₁, h'⟩ else 0) +
            (if h' : D₃.degree = m then V.1 ⟨.mk D₃, h'⟩ else 0)
        rw [dif_neg h2, dif_neg h3, dif_neg h4, dif_neg hm]⟩
  left_inv W := by
    refine Subtype.ext (funext fun C => ?_)
    by_cases h : C.degree = m
    · exact dif_pos h
    · exact (dif_neg h).trans ((mem_weightSystem_iff.1 W.2).1 C h).symm
  right_inv V := Subtype.ext (funext fun C => dif_pos C.2)

/-- `weightSystem F m` is linearly isomorphic to the printed degree-`m` weight systems
(Bar-Natan, On the Vassiliev knot invariants, Definition 1.6, p. 4; Chmutov–Duzhin–Mostovoy,
Introduction to Vassiliev Knot Invariants, Definition 4.1.3, p. 99): the functions on the chord
diagrams of degree `m` satisfying (1) (1T) and (2) (4T), by restriction and extension by zero. -/
theorem nonempty_weightSystemEquivPrinted (F : Type*) [CommRing F] (m : ℕ) :
    Nonempty (weightSystem F m ≃ₗ[F] printedWeightSystem F m) :=
  ⟨weightSystemEquivPrinted F m⟩

/-- The submodules `weightSystem F m` are independent: each degree-`m` piece of the graded space
`𝒲 = ⨁ₘ 𝒲ₘ` of Bar-Natan, On the Vassiliev knot invariants, Definition 1.6, p. 4, meets the span
of the other pieces in zero. -/
theorem iSupIndep_weightSystem (F : Type*) [CommRing F] : iSupIndep (weightSystem F) := by
  intro m
  rw [Submodule.disjoint_def]
  intro W hW hW'
  have hle : (⨆ (j : ℕ) (_ : j ≠ m), weightSystem F j) ≤
      ⨅ (C : ChordDiagram) (_ : C.degree = m),
        LinearMap.ker (LinearMap.proj C : (ChordDiagram → F) →ₗ[F] F) := by
    refine iSup_le fun j => iSup_le fun hj => le_iInf fun C => le_iInf fun hC => fun V hV => ?_
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    exact (mem_weightSystem_iff.1 hV).1 C (hC ▸ hj.symm)
  have h0 := hle hW'
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at h0
  funext C
  by_cases hC : C.degree = m
  · exact h0 C hC
  · exact (mem_weightSystem_iff.1 hW).1 C hC

/-- The diagram with one chord `{0, 1}`. -/
def oneChordDiagram : LinearChordDiagram where
  degree := 1
  pair i := if i = 0 then 1 else if i = 1 then 0 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i <;> rfl
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp only [h0, h1, ↓reduceIte]
  pair_eq_self i := by split_ifs <;> omega

/-- Read in the ambient space `ChordDiagram → F`, the `weightSystem F m` are NOT an internal direct
sum over a nontrivial ring: the constant function `1` is no sum of weight systems, all of which
vanish on the one-chord diagram (property (1) of Bar-Natan, On the Vassiliev knot invariants,
Definition 1.6, p. 4). By `iSupIndep_weightSystem` the sum is direct inside the supremum
`⨆ m, weightSystem F m`. -/
theorem not_isInternal_weightSystem (F : Type*) [CommRing F] [Nontrivial F] :
    ¬ DirectSum.IsInternal (weightSystem F) := by
  intro h
  have htop := h.submodule_iSup_eq_top
  have hle : (⨆ m, weightSystem F m) ≤
      LinearMap.ker (LinearMap.proj (ChordDiagram.mk oneChordDiagram) :
        (ChordDiagram → F) →ₗ[F] F) := by
    refine iSup_le fun m W hW => ?_
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    refine (mem_weightSystem_iff.1 hW).2.1 oneChordDiagram ⟨0, by decide, fun k hk hk' => ?_⟩
    exact absurd hk' (by change ¬ k < 1; omega)
  have h1 := hle (htop ▸ Submodule.mem_top : (1 : ChordDiagram → F) ∈ ⨆ m, weightSystem F m)
  rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.one_apply] at h1
  exact one_ne_zero h1

/-- The degree of a connected sum. -/
theorem concat_degree (D E : LinearChordDiagram) :
    (D.concat E).degree = D.degree + E.degree := rfl

/-- The pairing of a connected sum. -/
theorem concat_pair (D E : LinearChordDiagram) (i : ℕ) : (D.concat E).pair i =
    if i < 2 * D.degree then D.pair i else E.pair (i - 2 * D.degree) + 2 * D.degree := rfl

/-- The pairing of `D · E` on the endpoints of `E`. -/
theorem concat_pair_add (D E : LinearChordDiagram) (j : ℕ) :
    (D.concat E).pair (j + 2 * D.degree) = E.pair j + 2 * D.degree := by
  rw [concat_pair, if_neg (show ¬ j + 2 * D.degree < 2 * D.degree by omega), Nat.add_sub_cancel]

/-- The pairing of `D · E` on the endpoints of `D`. -/
theorem concat_pair_of_lt (D E : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    (D.concat E).pair i = D.pair i := by
  rw [concat_pair, if_pos hi]

/-- Connected sum is associative. -/
theorem concat_assoc (D E G : LinearChordDiagram) :
    (D.concat E).concat G = D.concat (E.concat G) := by
  refine LinearChordDiagram.ext (Nat.add_assoc _ _ _) (funext fun i => ?_)
  have hD : ∀ i < 2 * D.degree, D.pair i < 2 * D.degree := fun i hi => pair_lt_of_degree_eq rfl hi
  have hE : ∀ i < 2 * E.degree, E.pair i < 2 * E.degree := fun i hi => pair_lt_of_degree_eq rfl hi
  simp only [concat_pair, concat_degree, mul_add, Nat.sub_sub]
  by_cases h1 : i < 2 * D.degree
  · have := hD i h1
    rw [if_pos (show i < 2 * D.degree + 2 * E.degree by omega), if_pos h1, if_pos h1]
  · by_cases h2 : i < 2 * D.degree + 2 * E.degree
    · have := hE (i - 2 * D.degree) (by omega)
      rw [if_pos h2, if_neg h1, if_neg h1, if_pos (show i - 2 * D.degree < 2 * E.degree by omega)]
    · rw [if_neg h2, if_neg h1, if_neg (show ¬ i - 2 * D.degree < 2 * E.degree by omega)]
      omega

/-- The empty diagram is a right unit of connected sum. -/
theorem concat_empty (D : LinearChordDiagram) : D.concat empty = D := by
  refine LinearChordDiagram.ext (Nat.add_zero _) (funext fun i => ?_)
  rw [concat_pair]
  split_ifs with h
  · rfl
  · have := (D.pair_eq_self i).2 (by omega)
    rw [this]
    show i - 2 * D.degree + 2 * D.degree = i
    omega

/-- The empty diagram is a left unit of connected sum. -/
theorem empty_concat (D : LinearChordDiagram) : empty.concat D = D := by
  refine LinearChordDiagram.ext (Nat.zero_add _) (funext fun i => ?_)
  rw [concat_pair]
  show (if i < 2 * 0 then i else D.pair (i - 2 * 0) + 2 * 0) = D.pair i
  rw [if_neg (show ¬ i < 2 * 0 by omega), Nat.mul_zero, Nat.sub_zero, Nat.add_zero]

/-- A transposition fixes a point below both of its points. -/
theorem swap_of_lt {x y i : ℕ} (hx : i < x) (hy : i < y) : Equiv.swap x y i = i :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- A transposition fixes a point above both of its points. -/
theorem swap_of_gt {x y i : ℕ} (hx : x < i) (hy : y < i) : Equiv.swap x y i = i :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- A transposition of points below `N` keeps the points below `N` below `N`. -/
theorem swap_lt {x y i N : ℕ} (hx : x < N) (hy : y < N) (hi : i < N) : Equiv.swap x y i < N := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Transpositions commute with a shift. -/
theorem swap_shift (x y k s : ℕ) :
    Equiv.swap (x + s) (y + s) (k + s) = Equiv.swap x y k + s := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- A 4T quadruple followed by a fixed diagram `E` is a 4T quadruple. -/
theorem isFourTerm_concat_right {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄)
    (E : LinearChordDiagram) :
    IsFourTerm (D₁.concat E) (D₂.concat E) (D₃.concat E) (D₄.concat E) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hb, hD2, hD3, hD4⟩ := h
  have ha' : a < 2 * D₁.degree := by
    by_contra hc
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hb' : b < 2 * D₁.degree := hb ▸ pair_lt_of_degree_eq rfl ha'
  refine ⟨by rw [concat_degree, concat_degree, h2], by rw [concat_degree, concat_degree, h3],
    by rw [concat_degree, concat_degree, h4], a, b, ha, hab,
    by rw [concat_pair_of_lt _ _ ha', hb], fun i => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i < 2 * D₁.degree
    · rw [concat_pair_of_lt _ _ (show i < 2 * D₂.degree by omega),
        concat_pair_of_lt _ _ (swap_lt (show a - 1 < 2 * D₁.degree by omega) ha' hi), hD2 i]
    · rw [swap_of_gt (x := a - 1) (y := a) (i := i) (by omega) (by omega), concat_pair D₂,
        concat_pair D₁, if_neg (show ¬ i < 2 * D₂.degree by omega), if_neg hi, h2,
        swap_of_gt (x := a - 1) (y := a) (i := E.pair (i - 2 * D₁.degree) + 2 * D₁.degree)
          (by omega) (by omega)]
  · by_cases hi : i < 2 * D₁.degree
    · have hf : (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) <
          2 * D₁.degree := by split_ifs <;> omega
      rw [concat_pair_of_lt _ _ (show i < 2 * D₃.degree by omega), concat_pair_of_lt _ _ hf]
      exact hD3 i
    · have hf : (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) = i := by
        split_ifs <;> omega
      rw [hf, concat_pair D₃, concat_pair D₁, if_neg (show ¬ i < 2 * D₃.degree by omega), if_neg hi,
        h3]
      beta_reduce
      rw [if_neg (show ¬ E.pair (i - 2 * D₁.degree) + 2 * D₁.degree = a - 1 by omega),
        if_neg (show ¬ (a ≤ E.pair (i - 2 * D₁.degree) + 2 * D₁.degree ∧
          E.pair (i - 2 * D₁.degree) + 2 * D₁.degree < b) by omega)]
  · by_cases hi : i < 2 * D₁.degree
    · rw [concat_pair_of_lt _ _ (show i < 2 * D₄.degree by omega),
        concat_pair_of_lt _ _ (swap_lt (show b - 1 < 2 * D₃.degree by omega)
          (show b < 2 * D₃.degree by omega) (show i < 2 * D₃.degree by omega)), hD4 i]
    · rw [swap_of_gt (x := b - 1) (y := b) (i := i) (by omega) (by omega), concat_pair D₄,
        concat_pair D₃, if_neg (show ¬ i < 2 * D₄.degree by omega),
        if_neg (show ¬ i < 2 * D₃.degree by omega), h3, h4,
        swap_of_gt (x := b - 1) (y := b) (i := E.pair (i - 2 * D₁.degree) + 2 * D₁.degree)
          (by omega) (by omega)]

/-- A fixed diagram `E` followed by a 4T quadruple is a 4T quadruple. -/
theorem isFourTerm_concat_left {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄)
    (E : LinearChordDiagram) :
    IsFourTerm (E.concat D₁) (E.concat D₂) (E.concat D₃) (E.concat D₄) := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, hb, hD2, hD3, hD4⟩ := h
  have hE : ∀ i < 2 * E.degree, E.pair i < 2 * E.degree := fun i hi => pair_lt_of_degree_eq rfl hi
  refine ⟨by rw [concat_degree, concat_degree, h2], by rw [concat_degree, concat_degree, h3],
    by rw [concat_degree, concat_degree, h4], a + 2 * E.degree, b + 2 * E.degree, by omega,
    by omega, by rw [concat_pair_add, hb], fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases Nat.lt_or_ge i (2 * E.degree) with hi | hi
    · have := hE i hi
      rw [swap_of_lt (x := a + 2 * E.degree - 1) (y := a + 2 * E.degree) (i := i) (by omega)
          (by omega), concat_pair_of_lt _ _ hi, concat_pair_of_lt _ _ hi,
        swap_of_lt (x := a + 2 * E.degree - 1) (y := a + 2 * E.degree) (i := E.pair i) (by omega)
          (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * E.degree := ⟨i - 2 * E.degree, by omega⟩
      rw [show a + 2 * E.degree - 1 = a - 1 + 2 * E.degree by omega, swap_shift, concat_pair_add,
        concat_pair_add, swap_shift, hD2 j]
  · rcases Nat.lt_or_ge i (2 * E.degree) with hi | hi
    · have := hE i hi
      have hf : (if i = b + 2 * E.degree - 1 then a + 2 * E.degree - 1 else
          if a + 2 * E.degree - 1 ≤ i ∧ i < b + 2 * E.degree - 1 then i + 1 else i) = i := by
        split_ifs <;> omega
      rw [hf, concat_pair_of_lt _ _ hi, concat_pair_of_lt _ _ hi]
      beta_reduce
      rw [if_neg (show ¬ E.pair i = a + 2 * E.degree - 1 by omega),
        if_neg (show ¬ (a + 2 * E.degree ≤ E.pair i ∧ E.pair i < b + 2 * E.degree) by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * E.degree := ⟨i - 2 * E.degree, by omega⟩
      have hf : (if j + 2 * E.degree = b + 2 * E.degree - 1 then a + 2 * E.degree - 1 else
          if a + 2 * E.degree - 1 ≤ j + 2 * E.degree ∧ j + 2 * E.degree < b + 2 * E.degree - 1
          then j + 2 * E.degree + 1 else j + 2 * E.degree) =
          (if j = b - 1 then a - 1 else if a - 1 ≤ j ∧ j < b - 1 then j + 1 else j) +
            2 * E.degree := by
        split_ifs <;> omega
      rw [hf, concat_pair_add, concat_pair_add, hD3 j]
      beta_reduce
      generalize D₁.pair (if j = b - 1 then a - 1 else
        if a - 1 ≤ j ∧ j < b - 1 then j + 1 else j) = x
      split_ifs <;> omega
  · rcases Nat.lt_or_ge i (2 * E.degree) with hi | hi
    · have := hE i hi
      rw [swap_of_lt (x := b + 2 * E.degree - 1) (y := b + 2 * E.degree) (i := i) (by omega)
          (by omega), concat_pair_of_lt _ _ hi, concat_pair_of_lt _ _ hi,
        swap_of_lt (x := b + 2 * E.degree - 1) (y := b + 2 * E.degree) (i := E.pair i) (by omega)
          (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * E.degree := ⟨i - 2 * E.degree, by omega⟩
      rw [show b + 2 * E.degree - 1 = b - 1 + 2 * E.degree by omega, swap_shift, concat_pair_add,
        concat_pair_add, swap_shift, hD4 j]

section Algebra

variable (R : Type*) [CommRing R]

/-- The span of the 4T elements `D₂ + D₄ - D₁ - D₃` in the free module on linear chord diagrams
(the relation as `LinearChordDiagram.IsFourTerm` words it). -/
noncomputable def fourTermSpan : Submodule R (LinearChordDiagram →₀ R) :=
  Submodule.span R {x | ∃ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ ∧
    x = Finsupp.single D₂ 1 + Finsupp.single D₄ 1 - Finsupp.single D₁ 1 - Finsupp.single D₃ 1}

/-- Left connected sum with `D` on the free module. -/
noncomputable def concatLeft (D : LinearChordDiagram) :
    (LinearChordDiagram →₀ R) →ₗ[R] (LinearChordDiagram →₀ R) :=
  Finsupp.lmapDomain R R (D.concat ·)

/-- Left connected sum keeps the 4T span. -/
theorem fourTermSpan_le_comap_concatLeft (D : LinearChordDiagram) :
    fourTermSpan R ≤ (fourTermSpan R).comap (concatLeft R D) := by
  refine Submodule.span_le.2 fun x hx => Submodule.mem_comap.2 ?_
  obtain ⟨D₁, D₂, D₃, D₄, h, rfl⟩ := hx
  refine Submodule.subset_span ⟨_, _, _, _, isFourTerm_concat_left h D, ?_⟩
  simp only [concatLeft, map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Left connected sum with `D` on the quotient by the 4T span. -/
noncomputable def concatLeftQ (D : LinearChordDiagram) :
    Module.End R ((LinearChordDiagram →₀ R) ⧸ fourTermSpan R) :=
  (fourTermSpan R).mapQ (fourTermSpan R) (concatLeft R D) (fourTermSpan_le_comap_concatLeft R D)

/-- Left connected sum on the class of a diagram. -/
theorem concatLeftQ_mk (D G : LinearChordDiagram) (r : R) :
    concatLeftQ R D (Submodule.Quotient.mk (Finsupp.single G r)) =
      Submodule.Quotient.mk (Finsupp.single (D.concat G) r) := by
  simp only [concatLeftQ, Submodule.mapQ_apply, concatLeft, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- A linear map out of the quotient is fixed by its values on the diagrams. -/
theorem quotient_hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (LinearChordDiagram →₀ R) ⧸ fourTermSpan R →ₗ[R] M}
    (h : ∀ G, f (Submodule.Quotient.mk (Finsupp.single G 1)) =
      g (Submodule.Quotient.mk (Finsupp.single G 1))) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (h G))

/-- The action of the monoid algebra on the quotient by left connected sum. -/
noncomputable def concatAction :
    MonoidAlgebra R LinearChordDiagram →ₐ[R]
      Module.End R ((LinearChordDiagram →₀ R) ⧸ fourTermSpan R) :=
  LinearChordDiagram.liftMul R (concatLeftQ R)
    (show concatLeftQ R LinearChordDiagram.empty = 1 from quotient_hom_ext R fun G => by
      rw [concatLeftQ_mk, empty_concat, Module.End.one_apply])
    (show ∀ D E, concatLeftQ R (D.concat E) = concatLeftQ R D * concatLeftQ R E from
      fun D E => quotient_hom_ext R fun G => by
        rw [Module.End.mul_apply, concatLeftQ_mk, concatLeftQ_mk, concatLeftQ_mk, concat_assoc])

/-- The action respects the relations of `A(↑)`. -/
theorem concatAction_rel {x y : MonoidAlgebra R LinearChordDiagram}
    (h : LinearChordDiagram.Rel R x y) : concatAction R x = concatAction R y := by
  refine h.map_eq (concatAction R) fun D₁ D₂ D₃ D₄ h => ?_
  rw [concatAction, liftMul_of, liftMul_of, liftMul_of, liftMul_of]
  refine quotient_hom_ext R fun G => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, concatLeftQ_mk, concatLeftQ_mk, concatLeftQ_mk,
    concatLeftQ_mk, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨_, _, _, _, isFourTerm_concat_right h G,
    sub_add_eq_sub_sub _ _ _⟩

/-- The action of `A(↑)` on the quotient by left connected sum. -/
noncomputable def actionA :
    LinearChordDiagramAlgebra R →ₐ[R]
      Module.End R ((LinearChordDiagram →₀ R) ⧸ fourTermSpan R) :=
  RingQuot.liftAlgHom R ⟨concatAction R, fun _ _ h => concatAction_rel R h⟩

/-- The action of a class. -/
theorem actionA_mk (x : MonoidAlgebra R LinearChordDiagram) :
    actionA R (RingQuot.mkAlgHom R _ x) = concatAction R x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- `A(↑)` to the quotient: the action on the class of the empty diagram. -/
noncomputable def toQuotient :
    LinearChordDiagramAlgebra R →ₗ[R] (LinearChordDiagram →₀ R) ⧸ fourTermSpan R where
  toFun x := actionA R x (Submodule.Quotient.mk (Finsupp.single empty 1))
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' r x := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The 4T elements vanish in `A(↑)`. -/
theorem fourTermSpan_le_ker :
    fourTermSpan R ≤ LinearMap.ker (Finsupp.linearCombination R fun D =>
      (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (MonoidAlgebra.of R LinearChordDiagram D) :
        LinearChordDiagramAlgebra R)) := by
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨D₁, D₂, D₃, D₄, h, rfl⟩ := hx
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  have e := RingQuot.mkAlgHom_rel R
    (LinearChordDiagram.Rel.fourTerm (R := R) h)
  rw [map_add, map_add] at e
  rw [e]
  abel

/-- The quotient to `A(↑)`: a diagram to its class. -/
noncomputable def ofQuotient :
    (LinearChordDiagram →₀ R) ⧸ fourTermSpan R →ₗ[R] LinearChordDiagramAlgebra R :=
  (fourTermSpan R).liftQ _ (fourTermSpan_le_ker R)

/-- `ofQuotient` on the class of a diagram. -/
theorem ofQuotient_mk (D : LinearChordDiagram) (r : R) :
    ofQuotient R (Submodule.Quotient.mk (Finsupp.single D r)) =
      r • (RingQuot.mkAlgHom R _
          (MonoidAlgebra.of R LinearChordDiagram D) : LinearChordDiagramAlgebra R) := by
  rw [ofQuotient, Submodule.liftQ_apply, Finsupp.linearCombination_single]

/-- `ofQuotient` turns the action into left multiplication. -/
theorem ofQuotient_concatAction (a : MonoidAlgebra R LinearChordDiagram)
    (q : (LinearChordDiagram →₀ R) ⧸ fourTermSpan R) :
    ofQuotient R (concatAction R a q) =
      (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) a :
        LinearChordDiagramAlgebra R) * ofQuotient R q := by
  induction a using MonoidAlgebra.induction_on generalizing q with
  | of D =>
    rw [concatAction, liftMul_of]
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    refine Finsupp.induction_linear z ?_ (fun f g hf hg => ?_) (fun G r => ?_)
    · simp only [Submodule.Quotient.mk_zero, map_zero, mul_zero]
    · simp only [Submodule.Quotient.mk_add, map_add, hf, hg, mul_add]
    · rw [concatLeftQ_mk, ofQuotient_mk, ofQuotient_mk, mul_smul_comm, ← map_mul,
        LinearChordDiagram.of_concat]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]
  | smul r a ha =>
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, ha, smul_mul_assoc]

/-- `A(↑)` against the span of linear chord diagrams modulo the 4T relations. -/
noncomputable def linearEquivQuotient :
    LinearChordDiagramAlgebra R ≃ₗ[R] (LinearChordDiagram →₀ R) ⧸ fourTermSpan R :=
  LinearEquiv.ofLinearMap (f := toQuotient R) (g := ofQuotient R)
    (quotient_hom_ext R fun G => by
      rw [LinearMap.comp_apply, ofQuotient_mk, one_smul, LinearMap.id_apply]
      show actionA R _ _ = _
      rw [actionA_mk]
      rw [concatAction, liftMul_of, concatLeftQ_mk, concat_empty])
    (LinearMap.ext fun x => by
      obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      show ofQuotient R (actionA R _ _) = _
      rw [actionA_mk, ofQuotient_concatAction, ofQuotient_mk, one_smul,
        LinearChordDiagram.of_empty, map_one, mul_one])

/-- `linearEquivQuotient` on the class of a diagram. -/
theorem linearEquivQuotient_mk (D : LinearChordDiagram) :
    linearEquivQuotient R (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram D)) =
      Submodule.Quotient.mk (Finsupp.single D 1) := by
  show actionA R _ _ = _
  rw [actionA_mk]
  rw [concatAction, liftMul_of, concatLeftQ_mk, concat_empty]

/-- The printed `A(↑)` (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants,
§4.7, pp. 115–116) against `LinearChordDiagramAlgebra R`: the free `R`-module on
`LinearChordDiagram` modulo the span of the `IsFourTerm` elements is linearly equivalent to the
presented algebra, the class of a diagram going to its class. Regime: the quotient module is
taken over a commutative ring. -/
theorem exists_linearEquiv_quotient_span_fourTerm :
    ∃ e : ((LinearChordDiagram →₀ R) ⧸ Submodule.span R
        {x : LinearChordDiagram →₀ R | ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram,
          LinearChordDiagram.IsFourTerm A₁ A₂ A₃ A₄ ∧
          x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 -
            Finsupp.single A₃ 1}) ≃ₗ[R] LinearChordDiagramAlgebra R,
      ∀ D : LinearChordDiagram, e (Submodule.Quotient.mk (Finsupp.single D 1)) =
        RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (MonoidAlgebra.of R LinearChordDiagram D) :=
  ⟨(linearEquivQuotient R).symm, fun D =>
    (linearEquivQuotient R).symm_apply_eq.2 (linearEquivQuotient_mk R D).symm⟩

/-- The product of `LinearChordDiagramAlgebra R` on the classes of diagrams is connected sum, the
product of the printed `A(↑)` (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot
Invariants, §4.7, p. 116). -/
theorem mk_mul_mk (D E : LinearChordDiagram) :
    (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (MonoidAlgebra.of R LinearChordDiagram D) :
        LinearChordDiagramAlgebra R) * RingQuot.mkAlgHom R _
            (MonoidAlgebra.of R LinearChordDiagram E) =
      RingQuot.mkAlgHom R _ (MonoidAlgebra.of R LinearChordDiagram (D.concat E)) := by
  rw [← map_mul, LinearChordDiagram.of_concat]

end Algebra

end VassilievAgreement
