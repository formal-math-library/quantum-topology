import Canon.Lemmas.ComplementaryLemmas.ClaspedBasis.TwoStrands
import Canon.Skein.Spider.Clasp

/-!
# Clasps

In the `G₂` spider, the weights of the strands that a cut path crosses are compared in the order of
the weight lattice, in which a weight is lowered by subtracting simple roots, and not coordinate by
coordinate.

A clasped basis has no members that vanish in the clasped web space, and gives a basis of this
space if and only if the members that vanish span the kernel. In the `A₁` spider the crossingless
matchings have this property; the members that are kept have no arc with both ends in one clasp.
-/

namespace Spider.ClaspSanity

open Spider Kuperberg

/-- One strand of type `2` weighs less than two strands of type `1`: the difference `2 λ₁ - λ₂` of
their weights is the short simple root of `G₂`. -/
theorem g2StrandWeight_two_lt :
    g2StrandWeight (.of 2) < g2StrandWeight (.ofList [1, 1]) := by
  refine lt_of_le_of_ne ⟨![1, 0], by decide⟩ fun h => ?_
  have h0 := congrFun (h : (g2StrandWeight (.of 2) : Fin 2 → ℤ) = _) 0
  revert h0
  decide

variable {R : Type*} [CommRing R] (D : LinearSpiderData (FreeMonoid ℕ) R)

/-- If one strand of type `2` cuts the clasp `[11]` off a web, the web belongs to the kernel of the
clasped web space. -/
theorem mem_g2ClaspKernel_of_heq_compose (hD : D.toSpiderData.IsPreSpider)
    {B : ClaspSeq (FreeMonoid ℕ)} (y : D.W (.ofList [1, 1] * star (.of 2)))
    (z : D.W (star (star (.of 2)) * ClaspSeq.unclasp B))
    (x : D.W (ClaspSeq.unclasp (ClaspSeq.ofTypes [.ofList [1, 1]] * B)))
    (hx : HEq x (D.compose y z)) :
    x ∈ g2ClaspKernel D (ClaspSeq.ofTypes [.ofList [1, 1]] * B) := by
  have hz : ∀ {c c' : FreeMonoid ℕ} (h : c = c') (z : D.W (star (star (.of 2)) * c)),
      HEq (D.compose y (cast (congrArg (fun s => (D.W (star (star (.of 2)) * s) : Type _)) h) z))
        (D.compose y z) := by
    rintro c _ rfl z
    rfl
  have hr : ∀ (a b : FreeMonoid ℕ) (_ : b = 1) (u : D.W (a * b)), HEq (D.rotate a b u) u := by
    rintro a _ rfl u
    exact hD.rotate_one_right a u
  have hB : ClaspSeq.unclasp B = ClaspSeq.unclasp B * ClaspSeq.unclasp 1 := by
    rw [map_one, mul_one]
  refine Submodule.subset_span ⟨1, B, ⟨.ofList [1, 1]⟩, by rw [one_mul], D.compose y
    (cast (congrArg (fun s => (D.W (star (star (.of 2)) * s) : Type _)) hB) z),
    ⟨.of 2, g2StrandWeight_two_lt, y, _, rfl⟩, eq_of_heq (hx.trans ((hz hB z).symm.trans ?_))⟩
  exact ((cast_heq _ _).trans ((hr _ _ (map_one _) _).trans (cast_heq _ _))).symm

section ClaspedBasis

variable {S : Type} [Monoid S] [StarMul S] {R : Type} [CommRing R]
  (D : LinearSpiderData.{0, 0, 0} S R) {Λ : Type} [Preorder Λ] (wt : S → Λ)

/-- At a clasp `[11]`, the tetravalent vertex of the `B₂` spider is the difference of two webs, one
that a path through a single strand `2` cuts off the clasp and one that a path through no strand
does.  Such a difference is in no clasped basis. -/
theorem sub_notMem_claspedBasis (C : ClaspSeq S) (Bs : Set (D.W (ClaspSeq.unclasp C)))
    (x y : D.W (ClaspSeq.unclasp C)) (hx : x ∈ D.claspCutWebs (fun s t => ¬ wt s ≤ wt t) C)
    (hy : y ∈ D.claspCutWebs (fun s t => ¬ wt s ≤ wt t) C) : x - y ∉ D.claspedBasis wt C Bs :=
  fun h => h.2 (sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy))

/-- Without clasps all webs are kept, other than the zero vector. -/
theorem claspedBasis_one (Bs : Set (D.W (ClaspSeq.unclasp 1))) :
    D.claspedBasis wt 1 Bs = Bs \ {0} := by
  have h : D.claspCutWebs (fun s t => ¬ wt s ≤ wt t) 1 = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, B, _, h, _⟩ =>
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _)) B h
  rw [LinearSpiderData.claspedBasis, LinearSpiderData.claspKernel, h, Submodule.span_empty]
  rfl

variable (C : ClaspSeq S) {ι : Type} (b : Module.Basis ι R (D.W (ClaspSeq.unclasp C)))

/-- The members of the basis of the clasped web space are the classes of webs. -/
theorem claspedBasisRel_apply
    (hb : D.claspKernel wt C ≤ Submodule.span R (Set.range b ∩ D.claspKernel wt C))
    (i : {i // b i ∉ D.claspKernel wt C}) :
    D.claspedBasisRel wt C b hb i = Submodule.Quotient.mk (b i) :=
  Module.Basis.mk_apply ..

/-- The members of the basis of the clasped web space are the classes of the clasped basis. -/
theorem range_claspedBasisRel
    (hb : D.claspKernel wt C ≤ Submodule.span R (Set.range b ∩ D.claspKernel wt C)) :
    Set.range (D.claspedBasisRel wt C b hb) =
      Submodule.Quotient.mk '' D.claspedBasis wt C (Set.range b) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨b i, ⟨⟨i, rfl⟩, i.2⟩, (claspedBasisRel_apply D wt C b hb i).symm⟩
  · rintro ⟨_, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
    exact ⟨⟨i, hi⟩, claspedBasisRel_apply D wt C b hb _⟩

/-- Only under the condition `hb` are the classes of the members that do not vanish a basis. -/
theorem claspKernel_le_span_of_linearIndependent
    (h : LinearIndependent R fun i : {i // b i ∉ D.claspKernel wt C} =>
      (Submodule.Quotient.mk (b i) : D.ClaspedWebSpace wt C)) :
    D.claspKernel wt C ≤ Submodule.span R (Set.range b ∩ D.claspKernel wt C) := by
  intro x hx
  have hx' : x ∈ Submodule.span R (Set.range b ∩ D.claspKernel wt C ∪
      Set.range fun i : {i // b i ∉ D.claspKernel wt C} => b i) := by
    refine Submodule.span_mono ?_ (b.mem_span x)
    rintro _ ⟨i, rfl⟩
    by_cases hi : b i ∈ D.claspKernel wt C
    · exact .inl ⟨⟨i, rfl⟩, hi⟩
    · exact .inr ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ((Submodule.span_union ..).le hx')
  have hz' := ((D.claspKernel wt C).add_mem_iff_right
    (Submodule.span_le.2 Set.inter_subset_right hy)).1 hx
  obtain rfl := Submodule.disjoint_def.1
    (Submodule.range_ker_disjoint (f := (D.claspKernel wt C).mkQ) h) z hz
    ((D.claspKernel wt C).ker_mkQ.ge hz')
  exact (add_zero y).symm ▸ hy

end ClaspedBasis

section TemperleyLieb

open CrossinglessMatching ComplementaryLemmas.ClaspedBasis

variable {R : Type} [CommRing R] (δ : R)

/-- The crossingless matchings, Kuperberg's basis webs of the `A₁` spider. -/
noncomputable def a1Basis (C : ClaspSeq (FreeMonoid Unit)) :
    Module.Basis (CrossinglessMatching (ClaspSeq.unclasp C).length) R
      ((a1Spider R δ).W (ClaspSeq.unclasp C)) :=
  (Finsupp.basisSingleOne : Module.Basis _ R (WebSpace R _))

/-- The crossingless matchings satisfy the condition `hb`, for every sequence of clasps. -/
theorem claspKernel_le_span_a1Basis (C : ClaspSeq (FreeMonoid Unit)) :
    (a1Spider R δ).claspKernel FreeMonoid.length C ≤ Submodule.span R
      (Set.range (a1Basis δ C) ∩ (a1Spider R δ).claspKernel FreeMonoid.length C) := by
  refine (span_inter_claspKernel δ C).ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨⟨m, rfl⟩, h⟩
  exact ⟨⟨m, congrFun Finsupp.coe_basisSingleOne m⟩, h⟩

/-- Two clasps of two strands. -/
def twoClasps : ClaspSeq (FreeMonoid Unit) :=
  ClaspSeq.ofTypes [.ofList [(), ()], .ofList [(), ()]]

/-- Two strands from one clasp to the other are the only crossingless matching without an arc
whose ends lie in one clasp. -/
theorem isClasped_two_two_iff (m : CrossinglessMatching (2 + 2)) :
    IsClasped [2, 2] m ↔ m = rainbow 2 := by
  constructor
  · intro h
    have (p : Fin 4 → Fin 4) (h : ∀ i, p (p i) = i) (h' : ∀ i, p i ≠ i)
        (h'' : ∀ i j, ¬ (i < j ∧ j < p i ∧ p i < p j)) (h₀ : p 0 ≠ 1) : p = Fin.rev := by
      revert p
      decide +kernel
    exact CrossinglessMatching.ext (this _ m.involutive m.ne_self m.noncrossing fun h₀ =>
      h (0 : Fin 4) ⟨0, by simp [h₀]⟩)
  · rintro rfl i ⟨l, hl, h⟩
    simp [rainbow] at h hl
    fin_cases i <;> interval_cases l <;> simp at h

/-- For two clasps of two strands in the `A₁` spider, one of the two basis webs is kept: the two
strands from one clasp to the other. -/
theorem claspedBasis_twoClasps [Nontrivial R] :
    (a1Spider R δ).claspedBasis FreeMonoid.length twoClasps (Set.range (a1Basis δ twoClasps)) =
      {a1Basis δ twoClasps (rainbow 2)} := by
  have h (m : CrossinglessMatching (2 + 2)) : a1Basis δ twoClasps m ∉
      (a1Spider R δ).claspKernel FreeMonoid.length twoClasps ↔ m = rainbow 2 :=
    ((single_mem_claspKernel_iff δ twoClasps m).not.trans not_not).trans (isClasped_two_two_iff m)
  ext x
  constructor
  · rintro ⟨⟨m, rfl⟩, hm⟩
    exact congrArg _ ((h m).1 hm)
  · rintro rfl
    exact ⟨⟨_, rfl⟩, (h _).2 rfl⟩

/-- The class of these two strands is a basis of the clasped web space. -/
theorem range_claspedBasisRel_twoClasps [Nontrivial R] :
    Set.range ((a1Spider R δ).claspedBasisRel FreeMonoid.length twoClasps (a1Basis δ twoClasps)
      (claspKernel_le_span_a1Basis δ twoClasps)) =
        {Submodule.Quotient.mk (a1Basis δ twoClasps (rainbow 2))} := by
  rw [range_claspedBasisRel, claspedBasis_twoClasps, Set.image_singleton]

/-- An internal clasp on two strands of the `A₁` spider is the Jones–Wenzl idempotent: the two
strands plus `r` times a cup below a cap, where `1 + r δ = 0`. -/
theorem internalClasp_two (P : (a1Spider R δ).InternalClasp FreeMonoid.length two) :
    ∃ r : R, 1 + r * δ = 0 ∧
      P.val = (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4) := by
  obtain ⟨r, hr⟩ : ∃ r : R, P.val - (a1Spider R δ).idWeb two =
      (r • Finsupp.single turnback 1 : WebSpace R 4) := by
    refine Submodule.span_induction ?_ ⟨0, (zero_smul R _).symm⟩ ?_ ?_ P.sub_idWeb_mem
    · rintro _ ⟨t, ht, y, z, rfl⟩
      exact exists_compose_eq_smul δ ht y z
    · rintro _ _ _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
      exact ⟨r + s, (add_smul r s _).symm⟩
    · rintro a _ _ ⟨r, rfl⟩
      exact ⟨a * r, smul_smul a r _⟩
  have hP : P.val = (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4) :=
    eq_add_of_sub_eq' hr
  refine ⟨r, ?_, hP⟩
  have h := P.compose_eq_zero 1 (by decide) (Finsupp.single arc 1 : WebSpace R 2)
  rw [hP] at h
  have h' : (0 : WebSpace R 2) = (1 + r * δ) • Finsupp.single arc 1 :=
    h.symm.trans (compose_arc δ r)
  simpa using (DFunLike.congr_fun h' arc).symm

/-- The Jones–Wenzl idempotent on two strands is an internal clasp. -/
noncomputable def jonesWenzlTwo {r : R} (hr : 1 + r * δ = 0) :
    (a1Spider R δ).InternalClasp FreeMonoid.length two where
  val := (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4)
  compose_self := compose_self_of_two δ hr
  compose_eq_zero t ht x := by
    obtain ⟨f, hf⟩ := exists_linearMap_compose (a1Spider R δ) two two t
    refine (hf _ _).trans ?_
    match t, ht with
    | .ofList [], _ =>
      obtain ⟨a, rfl⟩ := exists_eq_smul_arc (R := R) x
      have h := (hf _ _).symm.trans (compose_arc δ r)
      rw [hr] at h
      exact ((f _).map_smul a _).trans
        ((congrArg (a • ·) (h.trans (zero_smul R _))).trans (smul_zero a))
    | .ofList [()], _ =>
      rw [show x = 0 from eq_zero_of_three (R := R) x]
      exact map_zero _
  sub_idWeb_mem := by
    refine (congrArg (· ∈ Submodule.span R _) ?_).mpr (Submodule.smul_mem _ r
      (Submodule.subset_span ⟨1, by decide, _, _, (compose_arc_arc δ).symm⟩))
    exact add_sub_cancel_left (Finsupp.single through 1 : WebSpace R 4) _

/-- The `A₁` spider has an internal clasp on two strands if and only if `δ` is invertible. -/
theorem nonempty_internalClasp_two_iff :
    Nonempty ((a1Spider R δ).InternalClasp FreeMonoid.length two) ↔ IsUnit δ := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨r, hr, -⟩ := internalClasp_two δ P
    exact .of_mul_eq_one (-r) (by
      rw [mul_neg, mul_comm]; exact (eq_neg_of_add_eq_zero_left hr).symm)
  · rintro ⟨u, rfl⟩
    exact ⟨jonesWenzlTwo _ (r := -↑u⁻¹) (by simp)⟩

end TemperleyLieb

section InternalClasp

variable {S : Type} [Monoid S] [StarMul S] {R : Type} [CommRing R]
  (D : LinearSpiderData.{0, 0, 0} S R) {Λ : Type} [Preorder Λ] (wt : S → Λ) {s : S}

/-- If no word weighs less than `s`, the internal clasp on `s` is the identity. -/
theorem internalClasp_val_eq_idWeb (hs : ∀ t, ¬ wt t < wt s) (P : D.InternalClasp wt s) :
    P.val = D.idWeb s := by
  have h := P.sub_idWeb_mem
  rw [show {x | ∃ (t : S) (_ : wt t < wt s) (y : D.W (star s * t)) (z : D.W (star t * s)),
    x = D.compose y z} = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨t, ht, _⟩ => hs t ht,
    Submodule.span_empty, Submodule.mem_bot] at h
  exact sub_eq_zero.1 h

/-- Clasping twice is clasping once: the cabling of an internal clasp is its closure. -/
theorem claspedCabling_val (P : D.InternalClasp wt s) :
    D.claspedCabling wt P P.val = D.stitch (star s) 1
      (cast (congrArg (fun x => (D.W x : Type)) (by rw [star_star, mul_one])) P.val) := by
  rw [LinearSpiderData.claspedCabling, P.compose_self]

end InternalClasp

/-- Of the clasps with two strands up and one down, the one that lists the strands up first is
segregated, and the one with the strand down in the middle is not. -/
theorem isSegregatedClasp_up_up_down : IsSegregatedClasp ⟨.ofList [1, 1, -1]⟩ ∧
    ¬ IsSegregatedClasp ⟨.ofList [1, -1, 1]⟩ := by
  refine ⟨⟨2, 1, rfl⟩, ?_⟩
  rintro ⟨n, _ | k, h⟩
  · have h' := congrArg (-1 ∈ ·) h
    simp at h'
  · have h' := congrArg List.getLast? h
    rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat] at h'
    revert h'
    decide

end Spider.ClaspSanity
