/-
Tests for the moves on the words that describe a handlebody of a Heegaard splitting.
-/
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.TraceChart
import Canon.Published2.Casson.Representations
import Canon.Published2.Casson.Words
import Mathlib.Algebra.Group.End

/-!
# Tests for the moves on the words of a handlebody

* Stabilisation: the standard handlebodies, the relation of the surface group, and the group of the
  3-manifold, which does not change; in the representation spaces the stabilised splitting is the
  old one with the equations `A' = B' = 1`.
* The twist about a separating curve: the case of one handle, the automorphism of the surface group,
  its powers, its trivial action in homology, and an example in genus two where no conjugation gives
  the same.
-/

namespace Published2.Casson.WordsSanity

open Matrix (specialUnitaryGroup)
open commutatorElement

variable {g : ℕ}

/-! ### Stabilisation -/

section Stabilise

variable (α β α' β' : Fin g → FreeGroup (Fin g))

/-- Value. The stabilisation of the standard handlebody, in which the first generators of all pairs
are free generators and the second ones bound discs, is the standard handlebody. -/
theorem stabilise_standard :
    stabilise (g := g) FreeGroup.of (fun _ => 1) = (FreeGroup.of, fun _ => 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    induction i using Fin.lastCases <;> simp [stabilise]

/-- Property. The old words stay, in the free group with one more generator. -/
theorem stabilise_castSucc (i : Fin g) :
    (stabilise α β).1 i.castSucc = FreeGroup.map Fin.castSucc (α i) ∧
      (stabilise α β).2 i.castSucc = FreeGroup.map Fin.castSucc (β i) := by
  simp [stabilise]

/-- Property. The value of the relation of the surface is the old one.  So the stabilised words are
again the images of standard generators of a closed surface. -/
theorem lift_relator_stabilise :
    FreeGroup.lift (Sum.elim (stabilise α β).1 (stabilise α β).2) (SurfaceGroup.relator (g + 1)) =
      FreeGroup.map Fin.castSucc (FreeGroup.lift (Sum.elim α β) (SurfaceGroup.relator g)) := by
  simp only [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  rw [List.ofFn_succ', List.prod_concat]
  simp [stabilise, Function.comp_def, map_commutatorElement]

/-- Property. If the loops of the surface generate the group of the handlebody, then they do so
after the stabilisation. -/
theorem surjective_stabilise (h : Function.Surjective (FreeGroup.lift (Sum.elim α β))) :
    Function.Surjective (FreeGroup.lift (Sum.elim (stabilise α β).1 (stabilise α β).2)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  induction i using Fin.lastCases with
  | last => exact ⟨FreeGroup.of (Sum.inl (Fin.last g)), by simp [stabilise]⟩
  | cast i =>
    obtain ⟨w, hw⟩ := h (FreeGroup.of i)
    refine ⟨FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc) w, ?_⟩
    have h1 : (FreeGroup.lift (Sum.elim (stabilise α β).1 (stabilise α β).2)).comp
        (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc)) =
        (FreeGroup.map Fin.castSucc).comp (FreeGroup.lift (Sum.elim α β)) := by
      ext1 k
      rcases k with k | k <;> simp [stabilise]
    refine (DFunLike.congr_fun h1 w).trans ?_
    simp [hw]

/-- The pairs of homomorphisms of the groups of two handlebodies to a group `K` that agree on the
common boundary surface: the homomorphisms to `K` of the group of the 3-manifold that the two
handlebodies form. -/
def gluedHom (K : Type*) [Group K] (α β α' β' : Fin g → FreeGroup (Fin g)) :
    Set ((FreeGroup (Fin g) →* K) × (FreeGroup (Fin g) →* K)) :=
  {ρ | (∀ i, ρ.1 (α i) = ρ.2 (α' i)) ∧ ∀ i, ρ.1 (β i) = ρ.2 (β' i)}

/-- A pair agrees on the stabilised surface when its restriction agrees on the old surface and it is
trivial on the two new free generators. -/
theorem mem_gluedHom_stabilise_iff {K : Type*} [Group K]
    {ρ : (FreeGroup (Fin (g + 1)) →* K) × (FreeGroup (Fin (g + 1)) →* K)} :
    ρ ∈ gluedHom K (stabilise α β).1 (stabilise α β).2 (stabilise β' α').2 (stabilise β' α').1 ↔
      (ρ.1.comp (FreeGroup.map Fin.castSucc), ρ.2.comp (FreeGroup.map Fin.castSucc)) ∈
        gluedHom K α β α' β' ∧
        ρ.1 (FreeGroup.of (Fin.last g)) = 1 ∧ ρ.2 (FreeGroup.of (Fin.last g)) = 1 := by
  simp only [gluedHom, Set.mem_ofPred_eq, Fin.forall_fin_succ', stabilise, Fin.snoc_castSucc,
    Fin.snoc_last, map_one, MonoidHom.comp_apply]
  tauto

/-- The homomorphism of the larger free group that is trivial on the new generator. -/
def retract (g : ℕ) : FreeGroup (Fin (g + 1)) →* FreeGroup (Fin g) :=
  FreeGroup.lift (Fin.snoc FreeGroup.of 1)

/-- The value at the new generator. -/
theorem retract_last (g : ℕ) : retract g (FreeGroup.of (Fin.last g)) = 1 := by
  simp [retract]

/-- A homomorphism that is trivial on the new generator is determined by its restriction. -/
theorem comp_retract {K : Type*} [Group K] {ρ : FreeGroup (Fin (g + 1)) →* K}
    (h : ρ (FreeGroup.of (Fin.last g)) = 1) :
    (ρ.comp (FreeGroup.map Fin.castSucc)).comp (retract g) = ρ := by
  ext1 i
  induction i using Fin.lastCases <;> simp [retract, h]

/-- The retraction is the identity on the words in the old generators. -/
theorem retract_comp_map : (retract g).comp (FreeGroup.map Fin.castSucc) = MonoidHom.id _ := by
  ext1 i
  simp [retract]

/-- Property. A stabilisation does not change the 3-manifold: for every group `K`, the homomorphisms
to `K` of the group of the 3-manifold before and after the stabilisation correspond to each other by
restriction. -/
theorem bijOn_gluedHom (K : Type*) [Group K] :
    Set.BijOn
      (fun ρ => (ρ.1.comp (FreeGroup.map Fin.castSucc), ρ.2.comp (FreeGroup.map Fin.castSucc)))
      (gluedHom K (stabilise α β).1 (stabilise α β).2 (stabilise β' α').2 (stabilise β' α').1)
      (gluedHom K α β α' β') := by
  refine ⟨fun ρ hρ => ((mem_gluedHom_stabilise_iff ..).1 hρ).1, fun ρ hρ σ hσ h => ?_,
    fun σ hσ => ?_⟩
  · obtain ⟨-, h1, h2⟩ := (mem_gluedHom_stabilise_iff ..).1 hρ
    obtain ⟨-, h3, h4⟩ := (mem_gluedHom_stabilise_iff ..).1 hσ
    rw [Prod.mk.injEq] at h
    exact Prod.ext (by rw [← comp_retract h1, h.1, comp_retract h3])
      (by rw [← comp_retract h2, h.2, comp_retract h4])
  · have h : ∀ τ : FreeGroup (Fin g) →* K,
        (τ.comp (retract g)).comp (FreeGroup.map Fin.castSucc) = τ := fun τ => by
      rw [MonoidHom.comp_assoc, retract_comp_map, MonoidHom.comp_id]
    refine ⟨(σ.1.comp (retract g), σ.2.comp (retract g)), (mem_gluedHom_stabilise_iff ..).2 ?_,
      Prod.ext (h _) (h _)⟩
    rw [h, h]
    simpa [retract_last] using hσ

/-- Non-example. If the same one of the two new curves bounds in both handlebodies, then the
3-manifold changes: from the 3-sphere one gets `S¹ × S²`, whose group has non-trivial homomorphisms
to the integers. -/
theorem exists_gluedHom_ne_one (α β α' β' : Fin 0 → FreeGroup (Fin 0)) :
    ∃ ρ ∈ gluedHom (Multiplicative ℤ) (stabilise α β).1 (stabilise α β).2 (stabilise α' β').1
      (stabilise α' β').2, ρ.1 ≠ 1 := by
  let ρ : FreeGroup (Fin 1) →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  refine ⟨(ρ, ρ), ?_, fun h => ?_⟩
  · simp [gluedHom, stabilise, Fin.snoc]
  · have h1 := DFunLike.congr_fun h (FreeGroup.of 0)
    simp [ρ] at h1

/-- A representation that is trivial on the new generator is irreducible when its restriction is. -/
theorem isIrreducible_comp_map_iff {ρ : FreeGroup (Fin (g + 1)) →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ρ (FreeGroup.of (Fin.last g)) = 1) :
    SU2Rep.IsIrreducible (ρ.comp (FreeGroup.map Fin.castSucc)) ↔ SU2Rep.IsIrreducible ρ := by
  refine forall_congr' fun W => imp_congr_left ⟨fun hW γ => ?_, fun hW γ => hW _⟩
  rw [← comp_retract h]
  exact hW _

/-- Property. In the space of the irreducible `SU(2)`-representations of the stabilised surface,
with the values `A'` and `B'` on the two new curves, those which extend to both handlebodies are
given by the equations `A' = 1` and `B' = 1` and the old representations that extend to both
handlebodies. -/
theorem mem_inter_handlebodyImage_iff {u} :
    u ∈ handlebodyImage (stabilise α β).1 (stabilise α β).2 ∩
        handlebodyImage (stabilise β' α').2 (stabilise β' α').1 ↔
      (u.1 (Fin.last g) = 1 ∧ u.2 (Fin.last g) = 1) ∧
        (fun i => u.1 (Fin.castSucc i), fun i => u.2 (Fin.castSucc i)) ∈
          handlebodyImage α β ∩ handlebodyImage α' β' := by
  constructor
  · rintro ⟨⟨ρ, hρ, rfl⟩, σ, hσ, h⟩
    rw [Prod.mk.injEq, funext_iff, funext_iff] at h
    obtain ⟨h1, h2, h3⟩ := (mem_gluedHom_stabilise_iff α β α' β' (ρ := (ρ, σ))).1
      ⟨fun i => (h.1 i).symm, fun i => (h.2 i).symm⟩
    refine ⟨?_, ⟨_, (isIrreducible_comp_map_iff h2).2 hρ, ?_⟩,
      ⟨_, (isIrreducible_comp_map_iff h3).2 hσ, ?_⟩⟩
    · simpa [stabilise] using h2
    · simp [stabilise]
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simpa [stabilise] using (h1.1 i).symm
      · simpa [stabilise] using (h1.2 i).symm
  · rintro ⟨⟨h1, h2⟩, ⟨ρ, hρ, h3⟩, σ, hσ, h4⟩
    have h (τ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ) (x : FreeGroup (Fin g)) :
        τ (retract g (FreeGroup.map Fin.castSucc x)) = τ x :=
      congrArg τ (DFunLike.congr_fun retract_comp_map x)
    have hi {τ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ}
        (hτ : SU2Rep.IsIrreducible τ) : SU2Rep.IsIrreducible (τ.comp (retract g)) := by
      rwa [← isIrreducible_comp_map_iff (by simp [retract_last]), MonoidHom.comp_assoc,
        retract_comp_map]
    rw [Prod.mk.injEq, funext_iff, funext_iff] at h3 h4
    refine ⟨⟨_, hi hρ, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩,
      _, hi hσ, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;>
      induction i using Fin.lastCases <;> simp [stabilise, h, h1, h2, h3, h4, retract_last]

end Stabilise

/-! ### The twist about a separating curve -/

section Twist

variable {G : Type*} [Group G] (α β : Fin g → G) (h : ℕ) (k l : ℤ)

/-- Value. For the curve around the first handle, the first pair is conjugated by the powers of its
commutator and the others stay. -/
theorem separatingTwist_one (α β : Fin (g + 1) → G) :
    separatingTwist 1 k α β =
      (Fin.cons (⁅α 0, β 0⁆ ^ k * α 0 * ⁅α 0, β 0⁆ ^ (-k)) fun i => α i.succ,
        Fin.cons (⁅α 0, β 0⁆ ^ k * β 0 * ⁅α 0, β 0⁆ ^ (-k)) fun i => β i.succ) := by
  have hc : FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord (g + 1) 1) = ⁅α 0, β 0⁆ := by
    simp [SurfaceGroup.separatingWord, SurfaceGroup.handleWord, List.finRange_succ,
      map_commutatorElement]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    induction i using Fin.cases <;> simp [separatingTwist, hc]

/-- Property. The twist is compatible with homomorphisms. -/
theorem separatingTwist_map {K : Type*} [Group K] (f : G →* K) :
    separatingTwist h k (f ∘ α) (f ∘ β) =
      (f ∘ (separatingTwist h k α β).1, f ∘ (separatingTwist h k α β).2) := by
  have hc (w : FreeGroup (Fin g ⊕ Fin g)) :
      FreeGroup.lift (Sum.elim (f ∘ α) (f ∘ β)) w = f (FreeGroup.lift (Sum.elim α β) w) := by
    have h1 : FreeGroup.lift (Sum.elim (f ∘ α) (f ∘ β)) =
        f.comp (FreeGroup.lift (Sum.elim α β)) := by
      ext1 i
      rcases i with i | i <;> simp
    exact DFunLike.congr_fun h1 w
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [separatingTwist, hc, apply_ite f]

/-- Property. In an abelian group the twist changes nothing: it acts trivially in homology. -/
theorem separatingTwist_comm {A : Type*} [CommGroup A] (α β : Fin g → A) :
    separatingTwist h k α β = (α, β) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [separatingTwist]

/-- The value of the twisted generators on the boundary of some of the first `h` handles. -/
theorem lift_handleWord_of_lt (L : List (Fin g)) (hL : ∀ i ∈ L, (i : ℕ) < h) :
    FreeGroup.lift (Sum.elim (separatingTwist h k α β).1 (separatingTwist h k α β).2)
        (SurfaceGroup.handleWord L) =
      FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) ^ k *
        FreeGroup.lift (Sum.elim α β) (SurfaceGroup.handleWord L) *
        (FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) ^ k)⁻¹ := by
  set c := FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) with hc
  rw [SurfaceGroup.handleWord, map_list_prod, map_list_prod, List.map_map, List.map_map,
    ← MulAut.conj_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl,
    Sum.elim_inr, MulAut.conj_apply]
  simp [separatingTwist, hL i hi, hc]

/-- The value of the twisted generators on the boundary of some of the other handles. -/
theorem lift_handleWord_of_le (L : List (Fin g)) (hL : ∀ i ∈ L, h ≤ (i : ℕ)) :
    FreeGroup.lift (Sum.elim (separatingTwist h k α β).1 (separatingTwist h k α β).2)
        (SurfaceGroup.handleWord L) =
      FreeGroup.lift (Sum.elim α β) (SurfaceGroup.handleWord L) := by
  rw [SurfaceGroup.handleWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl,
    Sum.elim_inr]
  simp [separatingTwist, (hL i hi).not_gt]

/-- Property. The twist fixes the curve about which it is taken. -/
theorem lift_separatingWord_separatingTwist :
    FreeGroup.lift (Sum.elim (separatingTwist h k α β).1 (separatingTwist h k α β).2)
        (SurfaceGroup.separatingWord g h) =
      FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) := by
  refine (lift_handleWord_of_lt α β h k _ fun i hi => ?_).trans ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hi
    simpa using (lt_min_iff.1 hj).1
  · rw [mul_inv_eq_iff_eq_mul]
    exact ((Commute.refl _).zpow_left k).eq

/-- Property. The twist respects the relation of the surface group. -/
theorem lift_relator_separatingTwist :
    FreeGroup.lift (Sum.elim (separatingTwist h k α β).1 (separatingTwist h k α β).2)
        (SurfaceGroup.relator g) =
      FreeGroup.lift (Sum.elim α β) (SurfaceGroup.relator g) := by
  have hr : SurfaceGroup.relator g = SurfaceGroup.separatingWord g h *
      SurfaceGroup.handleWord ((List.finRange g).drop h) := by
    rw [SurfaceGroup.relator, SurfaceGroup.separatingWord, SurfaceGroup.handleWord,
      SurfaceGroup.handleWord, ← List.prod_append, ← List.map_append, List.take_append_drop,
      List.ofFn_eq_map]
  rw [hr, map_mul, map_mul, lift_separatingWord_separatingTwist, lift_handleWord_of_le]
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hi
  simp

/-- Property. The numbers of twists add up. -/
theorem separatingTwist_separatingTwist :
    separatingTwist h k (separatingTwist h l α β).1 (separatingTwist h l α β).2 =
      separatingTwist h (k + l) α β := by
  rw [separatingTwist.eq_1 h k, lift_separatingWord_separatingTwist]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · simp only [separatingTwist]
    split_ifs
    · simp [zpow_add, mul_assoc]
    · rfl

/-- Property. No twist and a twist about a curve that bounds a disc change nothing. -/
theorem separatingTwist_eq (h1 : k = 0 ∨
    FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) = 1) :
    separatingTwist h k α β = (α, β) := by
  have h2 : FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h) ^ k = 1 := by
    rcases h1 with rfl | h1
    · exact zpow_zero _
    · rw [h1, one_zpow]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [separatingTwist, h2]

/-- The two Dehn twists about the two standard curves of a handle, one after the other, on the
values at the two generators. -/
def handleTwists (x : G × G) : G × G := (x.1 * (x.2 * x.1⁻¹), x.2 * x.1⁻¹)

/-- Link. The chain relation: the twist about the boundary of a handle is the sixth power of the
product of the twists `b ↦ b a⁻¹` and `a ↦ a b` about the two standard curves of the handle. -/
theorem separatingTwist_one_eq_iterate (α β : Fin (g + 1) → G) :
    separatingTwist 1 1 α β =
      (Fin.cons (handleTwists^[6] (α 0, β 0)).1 fun i => α i.succ,
        Fin.cons (handleTwists^[6] (α 0, β 0)).2 fun i => β i.succ) := by
  rw [separatingTwist_one]
  congr 2
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, handleTwists,
      commutatorElement_def]
    group
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, handleTwists,
      commutatorElement_def]
    group

/-- Property. For a group with standard generators, such as the fundamental group of a closed
oriented surface, the twists are the powers of one automorphism of the group. -/
theorem exists_mulAut {a b : Fin g → G} (hab : SU2Rep.IsStandardGenerators a b) (h : ℕ) :
    ∃ φ : MulAut G, ∀ k : ℤ,
      separatingTwist h k a b = (fun i => (φ ^ k) (a i), fun i => (φ ^ k) (b i)) := by
  have hR : SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j => FreeGroup.of (Sum.inr j)) g = SurfaceGroup.relator g := by
    simp [SU2Rep.commutatorProd, SurfaceGroup.relator, commutatorElement_def,
      List.take_of_length_le]
  have hφ (k : ℤ) : ∃ φ : G →* G, separatingTwist h k a b = (φ ∘ a, φ ∘ b) := by
    obtain ⟨φ, hφ⟩ := hab.exists_hom
      (Sum.elim (separatingTwist h k a b).1 (separatingTwist h k a b).2) (by
        rw [hR, lift_relator_separatingTwist, ← hR, hab.lift_relator])
    refine ⟨φ, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · simpa using (hφ (FreeGroup.of (Sum.inl i))).symm
    · simpa using (hφ (FreeGroup.of (Sum.inr i))).symm
  choose φ hφ using hφ
  have hext {ψ χ : G →* G} (h1 : (ψ ∘ a, ψ ∘ b) = (χ ∘ a, χ ∘ b)) : ψ = χ := by
    refine hab.hom_ext fun i => ?_
    rcases i with i | i
    · exact congrFun (congrArg Prod.fst h1) i
    · exact congrFun (congrArg Prod.snd h1) i
  have hadd (k l : ℤ) : φ (k + l) = (φ l).comp (φ k) := hext <| by
    rw [← hφ, ← separatingTwist_separatingTwist, hφ l, separatingTwist_map, hφ k]
    rfl
  have hzero : φ 0 = MonoidHom.id G := hext <| by
    rw [← hφ, separatingTwist_eq _ _ _ _ (Or.inl rfl)]
    rfl
  let Φ : MulAut G := (φ 1).toMulEquiv (φ (-1))
    (by rw [← hadd, add_neg_cancel, hzero]) (by rw [← hadd, neg_add_cancel, hzero])
  have hΦ (k : ℤ) : ((Φ ^ k : MulAut G) : G →* G) = φ k := by
    induction k using Int.induction_on with
    | zero => exact hzero.symm
    | succ k ih =>
      rw [hadd, ← ih, add_comm, zpow_one_add]
      rfl
    | pred k ih =>
      rw [sub_eq_add_neg, hadd, ← ih, add_comm, zpow_add, zpow_neg_one]
      rfl
  exact ⟨Φ, fun k => (hφ k).trans (by rw [← hΦ]; rfl)⟩

/-- Example. In genus two no twist about the curve between the two handles is a conjugation: the
curve is essential on the closed surface. -/
theorem not_conj_separatingTwist {a b : Fin 2 → G} (hab : SU2Rep.IsStandardGenerators a b)
    (hk : k ≠ 0) (z : G) :
    separatingTwist 1 k a b ≠ (fun i => z * a i * z⁻¹, fun i => z * b i * z⁻¹) := by
  intro hz
  -- the affine maps `t ↦ 2 t` and `t ↦ t + 1` of the rational line
  let x : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
  let y : Equiv.Perm ℚ := Equiv.addRight 1
  obtain ⟨φ, hφ⟩ := hab.exists_hom (Sum.elim ![x, y] ![y, x]) (by
    simp [SU2Rep.commutatorProd, mul_assoc])
  have ha (i) : φ (a i) = ![x, y] i := by simpa using hφ (FreeGroup.of (Sum.inl i))
  have hb (i) : φ (b i) = ![y, x] i := by simpa using hφ (FreeGroup.of (Sum.inr i))
  have hc : ⁅x, y⁆ = y := by
    ext t
    simp only [commutatorElement_def, Equiv.Perm.mul_apply, x, y]
    simp
    ring
  rw [separatingTwist_one, Prod.mk.injEq] at hz
  have h0 : y ^ k * x * (y ^ k)⁻¹ = φ z * x * (φ z)⁻¹ := by
    simpa [ha, hb, map_commutatorElement, hc] using congrArg φ (congrFun hz.1 0)
  have h1 : x = φ z * x * (φ z)⁻¹ := by
    simpa [ha, hb] using congrArg φ (congrFun hz.2 1)
  have h2 : y ^ k * x = x * y ^ k := by rw [← mul_inv_eq_iff_eq_mul, h0, ← h1]
  have h3 := congrArg (fun e : Equiv.Perm ℚ => e 0) h2
  simp only [Equiv.Perm.mul_apply, x, y] at h3
  simp at h3
  exact hk (by exact_mod_cast (by linarith : (k : ℚ) = 0))

/-- Link. The representations of the surface that extend to the handlebody after the twists are the
old ones with the matrices of the first `h` handles conjugated. -/
theorem handlebodyImage_separatingTwist {F : Type*} [Group F] (α β : Fin g → F) :
    handlebodyImage (separatingTwist h k α β).1 (separatingTwist h k α β).2 =
      (fun u => separatingTwist h k u.1 u.2) '' handlebodyImage α β := by
  rw [handlebodyImage, handlebodyImage, Set.image_image]
  exact Set.image_congr fun ρ _ => (separatingTwist_map α β h k ρ).symm

end Twist

end Published2.Casson.WordsSanity
