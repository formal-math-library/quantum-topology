import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed.Sanity


noncomputable section
open JacobiDiagram (HalfEdge)
open JacobiDiagram JacobiAlgebra CircledJacobiSpace
namespace ChordDiagramDashedSanity
variable (R : Type*) [CommRing R]


def circledToFinsupp {X : TangleSkeleton} {Y : Type*} :
    CircledJacobiSpace R X Y →ₗ[R] (ℕ →₀ JacobiSpace R X Y) :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun p : JacobiDiagram X Y × ℕ =>
      Finsupp.single p.2 (Submodule.Quotient.mk (Finsupp.single p.1 1)))
    (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ => by
      have hL : (Finsupp.linearCombination R fun D : JacobiDiagram X Y =>
          Finsupp.single c (Submodule.Quotient.mk (Finsupp.single D (1 : R)) :
            JacobiSpace R X Y)) =
          Finsupp.lsingle c ∘ₗ Submodule.mkQ _ := by
        ext D; simp
      rw [SetLike.mem_coe, LinearMap.mem_ker, hx, Finsupp.linearCombination_mapDomain]
      change (Finsupp.linearCombination R fun D : JacobiDiagram X Y =>
          Finsupp.single c (Submodule.Quotient.mk (Finsupp.single D (1 : R)) :
            JacobiSpace R X Y)) r = 0
      rw [hL, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)]
      simp)

def finsuppToCircled {X : TangleSkeleton} {Y : Type*} :
    (ℕ →₀ JacobiSpace R X Y) →ₗ[R] CircledJacobiSpace R X Y :=
  Finsupp.lsum R fun c => Submodule.liftQ _
    (Submodule.mkQ _ ∘ₗ Finsupp.lmapDomain R R fun D : JacobiDiagram X Y => (D, c))
    (Submodule.span_le.2 fun r hr => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨r, c, hr, rfl⟩)

theorem circledToFinsupp_diagram {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (c : ℕ) : circledToFinsupp R (diagram R D c) =
      Finsupp.single c (Submodule.Quotient.mk (Finsupp.single D 1)) := by
  simp [circledToFinsupp, diagram]

theorem finsuppToCircled_single {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (c : ℕ) : finsuppToCircled R (Finsupp.single c (Submodule.Quotient.mk (Finsupp.single D 1))) =
      diagram R D c := by
  simp [finsuppToCircled, diagram]

def circledEquiv {X : TangleSkeleton} {Y : Type*} :
    CircledJacobiSpace R X Y ≃ₗ[R] (ℕ →₀ JacobiSpace R X Y) :=
  LinearEquiv.ofLinearMap (circledToFinsupp R) (finsuppToCircled R)
    (by
      ext c D
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
        LinearMap.id_comp]
      rw [finsuppToCircled_single, circledToFinsupp_diagram])
    (by
      ext p
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_comp,
        Finsupp.lsingle_apply]
      exact (congrArg (finsuppToCircled R) (circledToFinsupp_diagram R p.1 p.2)).trans
        (finsuppToCircled_single R p.1 p.2))

theorem circledEquiv_diagram {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (c : ℕ) :
    (circledEquiv R : CircledJacobiSpace R X Y ≃ₗ[R] (ℕ →₀ JacobiSpace R X Y)) (diagram R D c) =
      Finsupp.single c (Submodule.Quotient.mk (Finsupp.single D 1)) :=
  circledToFinsupp_diagram R D c

theorem relabel_degree_eq {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') (hin : ∀ e, (σ e).isInner = e.isInner) :
    D.degree = D'.degree := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have hcard : ∀ p : Bool → Bool,
      (D'.ends.filter fun e => p e.isInner).card = (D.ends.filter fun e => p e.isInner).card := by
    intro p
    have : D'.ends.filter (fun e => p e.isInner) =
        (D.ends.filter fun e => p e.isInner).map σ.toEmbedding := by
      ext x
      rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter, ← hmem,
        Equiv.apply_symm_apply, ← hin (σ.symm x), Equiv.apply_symm_apply]
    rw [this, Finset.card_map]
  unfold JacobiDiagram.degree
  exact (congrArg₂ (fun a b => (a / 3 + b) / 2) (hcard id) (hcard (!·))).symm

theorem isInner_swap_apply {X : TangleSkeleton} {Y : Type*} [DecidableEq (HalfEdge X Y)]
    (a b : HalfEdge X Y) (hab : a.isInner = b.isInner) (e : HalfEdge X Y) :
    (Equiv.swap a b e).isInner = e.isInner := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hab]
  · rw [h2, hab]
  · rfl

theorem iso_degree_eq {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y}
    (h : IsIso D D') : D.degree = D'.degree := by
  obtain ⟨σ, hσ, hv, hl, φ, hf, -⟩ := h
  refine relabel_degree_eq hσ fun e => ?_
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · obtain ⟨w, r, hw⟩ := hv v
    rw [hw]; rfl
  · obtain ⟨m, hm⟩ := hl y n
    rw [hm]; rfl
  · rw [hf]; rfl

theorem stu_degree_eq {X : TangleSkeleton} {Y : Type*} {S T U : JacobiDiagram X Y}
    (h : IsSTU S T U) : S.degree = T.degree ∧ T.degree = U.degree := by
  classical
  obtain ⟨v, j, t, t', htt, hS, hgap, hTU, hT⟩ := h
  refine ⟨?_, relabel_degree_eq hTU (isInner_swap_apply (.foot j t) (.foot j t') rfl)⟩
  have iI : ∀ w k, (HalfEdge.inner w k : HalfEdge X Y).isInner = true := fun _ _ => rfl
  have iL : ∀ y n, (HalfEdge.leg y n : HalfEdge X Y).isInner = false := fun _ _ => rfl
  have iF : ∀ i s, (HalfEdge.foot i s : HalfEdge X Y).isInner = false := fun _ _ => rfl
  have memS : ∀ e, e ∈ S.ends ↔ S.pair e ≠ e := fun e => by rw [Ne, S.pair_eq_self, not_not]
  have memT : ∀ e, e ∈ T.ends ↔ T.pair e ≠ e := fun e => by rw [Ne, T.pair_eq_self, not_not]
  have hpm : ∀ e ∈ S.ends, S.pair e ∈ S.ends := fun e he => by
    rw [memS, S.pair_pair]; exact fun h => (memS e).1 he h.symm
  have hft : S.pair (.foot j t) = .inner v 0 := by rw [← hS, S.pair_pair]
  have hv0 : HalfEdge.inner v 0 ∈ S.ends := (memS _).2 (by rw [hS]; simp)
  have hvk : ∀ k, HalfEdge.inner v k ∈ S.ends := fun k => S.inner_mem v 0 k hv0
  have hfS : HalfEdge.foot j t ∈ S.ends := (memS _).2 (by rw [hft]; simp)
  have hf'S : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
  have hV : ∀ e, e ∈ ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)) ↔
      ∃ k, e = .inner v k := fun e => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  have Tends : T.ends = insert (.foot j t') (S.ends \ {.inner v 0, .inner v 1, .inner v 2}) := by
    ext e
    rw [memT, hT e, Finset.mem_insert, Finset.mem_sdiff, hV]
    by_cases h1 : e = .foot j t
    · subst h1
      rw [if_pos rfl]
      refine iff_of_true ?_ (Or.inr ⟨hfS, by rintro ⟨k, hk⟩; cases hk⟩)
      split_ifs with hl
      · exact fun h => by simp at h; omega
      · intro hb
        have := congrArg S.pair hb
        rw [S.pair_pair, hft] at this
        simp at this
    rw [if_neg h1]
    by_cases h2 : e = .foot j t'
    · subst h2
      rw [if_pos rfl]
      refine iff_of_true ?_ (Or.inl rfl)
      split_ifs with hl
      · exact fun h => by simp at h; omega
      · intro ha
        exact hf'S (by rw [← ha]; exact hpm _ (hvk 1))
    rw [if_neg h2]
    by_cases h3 : ∃ k, e = .inner v k
    · rw [if_pos h3]
      refine iff_of_false (fun h => h rfl) ?_
      rintro (h | ⟨-, h⟩)
      · exact h2 h
      · exact h h3
    rw [if_neg h3]
    have hR : (e = .foot j t' ∨ e ∈ S.ends ∧ ¬ ∃ k, e = .inner v k) ↔ e ∈ S.ends :=
      ⟨fun h => h.elim (fun h' => absurd h' h2) And.left, fun h => Or.inr ⟨h, h3⟩⟩
    rw [hR]
    by_cases h4 : e = S.pair (.inner v 1)
    · rw [if_pos h4]
      exact iff_of_true (fun h => h2 h.symm) (by rw [h4]; exact hpm _ (hvk 1))
    rw [if_neg h4]
    by_cases h5 : e = S.pair (.inner v 2)
    · rw [if_pos h5]
      exact iff_of_true (fun h => h1 h.symm) (by rw [h5]; exact hpm _ (hvk 2))
    rw [if_neg h5, memS]
  have hV3 : ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp
  have hIsub : ({.inner v 0, .inner v 1, .inner v 2} : Finset (HalfEdge X Y)) ⊆
      S.ends.filter (·.isInner) := by
    intro e he
    obtain ⟨k, rfl⟩ := (hV e).1 he
    exact Finset.mem_filter.2 ⟨hvk k, rfl⟩
  have hI : T.ends.filter (·.isInner) =
      S.ends.filter (·.isInner) \ {.inner v 0, .inner v 1, .inner v 2} := by
    ext e
    simp only [Finset.mem_filter, Tends, Finset.mem_insert, Finset.mem_sdiff, hV]
    rcases e with ⟨w, k⟩ | ⟨y, n⟩ | ⟨i, s⟩ <;> simp [iI, iL, iF]
  have hN : T.ends.filter (!·.isInner) = insert (.foot j t') (S.ends.filter (!·.isInner)) := by
    ext e
    simp only [Finset.mem_filter, Tends, Finset.mem_insert, Finset.mem_sdiff, hV]
    rcases e with ⟨w, k⟩ | ⟨y, n⟩ | ⟨i, s⟩ <;> simp [iI, iL, iF]
  have hIle := Finset.card_le_card hIsub
  rw [hV3] at hIle
  unfold JacobiDiagram.degree
  rw [hI, hN, Finset.card_sdiff_of_subset hIsub, hV3,
    Finset.card_insert_of_notMem (by simp [hf'S])]
  omega

open Classical in
def freeDegreeProj {X : TangleSkeleton} {Y : Type*} (n : ℕ) :
    ((JacobiDiagram X Y × ℕ) →₀ R) →ₗ[R] ((JacobiDiagram X Y × ℕ) →₀ R) :=
  Finsupp.linearCombination R fun p => if p.1.degree = n then Finsupp.single p 1 else 0

theorem freeDegreeProj_single {X : TangleSkeleton} {Y : Type*} (n : ℕ) (D : JacobiDiagram X Y)
    (c : ℕ) (a : R) : freeDegreeProj R n (Finsupp.single (D, c) a) =
      if D.degree = n then Finsupp.single (D, c) a else 0 := by
  rw [freeDegreeProj, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem relator_homogeneous {X : TangleSkeleton} {Y : Type*} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : ∃ d, ∀ n c, freeDegreeProj R n (r.mapDomain (·, c)) =
      if d = n then r.mapDomain (·, c) else 0 := by
  classical
  cases hr with
  | @iso D D' h =>
    refine ⟨D.degree, fun n c => ?_⟩
    have h1 := iso_degree_eq h
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, map_sub, freeDegreeProj_single,
      ← h1]
    split_ifs <;> simp
  | @as D D' _ h =>
    obtain ⟨v, -, hσ⟩ := h
    refine ⟨D.degree, fun n c => ?_⟩
    have h1 := relabel_degree_eq hσ (isInner_swap_apply (.inner v 1) (.inner v 2) rfl)
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, freeDegreeProj_single,
      ← h1]
    split_ifs <;> simp
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, -, -, h12, h23⟩ := h
    have h1 := relabel_degree_eq h12 fun e => by
      rw [Equiv.Perm.mul_apply, isInner_swap_apply (.inner u 1) (.inner u 2) rfl,
        isInner_swap_apply (.inner u 2) (.inner w 1) rfl]
    have h2 := relabel_degree_eq h23 fun e => by
      rw [Equiv.Perm.mul_apply, isInner_swap_apply (.inner u 1) (.inner u 2) rfl,
        isInner_swap_apply (.inner u 2) (.inner w 1) rfl]
    refine ⟨D₁.degree, fun n c => ?_⟩
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, freeDegreeProj_single,
      ← h2, ← h1]
    split_ifs <;> simp
  | @stu S T U h =>
    obtain ⟨h1, h2⟩ := stu_degree_eq h
    refine ⟨S.degree, fun n c => ?_⟩
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, map_add,
      map_sub, freeDegreeProj_single, ← h2, ← h1]
    split_ifs <;> simp

def degreeProj {X : TangleSkeleton} {Y : Type*} (n : ℕ) :
    CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace R X Y :=
  Submodule.mapQ _ _ (freeDegreeProj R n) (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ => by
    obtain ⟨d, hd⟩ := relator_homogeneous R hr
    rw [SetLike.mem_coe, Submodule.mem_comap, hx, hd]
    split_ifs
    · exact Submodule.subset_span ⟨r, c, hr, rfl⟩
    · exact zero_mem _)

theorem degreeProj_diagram {X : TangleSkeleton} {Y : Type*} (n : ℕ) (D : JacobiDiagram X Y)
    (c : ℕ) : degreeProj R n (diagram R D c) = if D.degree = n then diagram R D c else 0 := by
  rw [diagram, degreeProj, Submodule.mapQ_apply, freeDegreeProj_single]
  split_ifs <;> simp

theorem gradedPart_isInternal (X : TangleSkeleton) (Y : Type*) :
    DirectSum.IsInternal (gradedPart R X Y) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro n
    have h1 : gradedPart R X Y n ≤ LinearMap.ker (degreeProj R n - LinearMap.id) := by
      refine Submodule.span_le.2 ?_
      rintro x ⟨D, c, hD, rfl⟩
      simp [degreeProj_diagram, hD]
    have h2 : (⨆ (m) (_ : m ≠ n), gradedPart R X Y m) ≤ LinearMap.ker (degreeProj R n) := by
      refine iSup₂_le fun m hm => Submodule.span_le.2 ?_
      rintro x ⟨D, c, hD, rfl⟩
      simp [degreeProj_diagram, hD, hm]
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have a := h1 hx
    have b := h2 hx'
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at a b
    rw [← a, b]
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction f using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add]
      exact add_mem hf hg
    | single p a =>
      have : (Submodule.Quotient.mk (Finsupp.single p a) : CircledJacobiSpace R X Y) =
          a • diagram R p.1 p.2 := by
        rw [diagram, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem p.1.degree (Submodule.subset_span ⟨p.1, p.2, rfl, rfl⟩))

end ChordDiagramDashedSanity
end
