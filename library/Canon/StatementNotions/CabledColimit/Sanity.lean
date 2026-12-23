/-
Tests for the colimit of the homologies of the cables of a framed link.
-/
import Canon.Lemmas.StatementNotions.CabledColimit.ColourSums
import Canon.Lemmas.StatementNotions.PairInsertion.RankOne
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Canon.Models.StatementNotions.CapCup
import Canon.StatementNotions.CabledColimit
import Canon.StatementNotions.PairInsertion.Sanity
import Canon.StatementNotions.StrandPermutation.Sanity

/-!
# Tests for the colimit of the homologies of cables

* In the colimit a class equals its images under all permutations of the parallels and under dotted
  annuli.  Maps that respect these are the maps of the colimit: the universal property.
* A class of the cable with `r i` pairs of opposite parallels and `|α i|` further ones is shifted
  down by `2|r| + |α|`.  With this shift the colimit is bigraded.
* Every element of one bidegree is the class of one element of the homology of one cable, and this
  has as many pairs of opposite parallels as we like.
* For a link without components the colimit is the homology of the empty link, one line in bidegree
  `(0, 0)`.
* For the unknot with framing `0` it has one basis element in each bidegree `(0, -2 * j)`.
* For other lasagna algebras than `gl₂` homology the same relations have a quotient that is zero, if
  every diagram keeps values.  In the theory of colourings it is zero if the number of colours is
  invertible, and not if this number is zero in the ring.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna Lasagna.ShiftedTheory FloerLinks.ColouringTheory

namespace StatementNotions.CabledColimitSanity

open CabledColimit

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {α : Fin m → ℤ}

/-- **The shift** makes up for a dotted annulus: this raises the quantum degree by `2` and adds two
parallels. -/
theorem shiftedDegree_addPair (c : (Fin m → ℕ) × (Fin m → ℕ)) (d : ℤ × ℤ) (i : Fin m) :
    shiftedDegree (c.1 + Pi.single i 1, c.2 + Pi.single i 1) (d + (0, 2)) = shiftedDegree c d := by
  have h : ∀ b : Fin m → ℕ, ∑ j, (((b + Pi.single i 1 : Fin m → ℕ) j : ℕ) : ℤ) =
      ∑ j, (b j : ℤ) + 1 := fun b => by
    simp [Finset.sum_add_distrib, Pi.single_apply]
  simp only [shiftedDegree, Finset.sum_add_distrib, h]
  exact Prod.ext (by simp) (by simp; ring)

/-- The number of parallels of the cable with `r i` pairs of opposite parallels and `|α i|` further
ones. -/
theorem shiftedDegree_pairs (r : Fin m → ℕ) (d : ℤ × ℤ) :
    shiftedDegree (fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat) d =
      (d.1, d.2 - (2 * ∑ i, (r i : ℤ) + ∑ i, |α i|)) := by
  have h : ∀ i, ((r i + (α i).toNat : ℕ) : ℤ) + (r i + (-α i).toNat : ℕ) = 2 * r i + |α i| := by
    intro i
    rcases abs_cases (α i) with h | h <;> push_cast <;> omega
  simp only [shiftedDegree, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact Prod.ext (sub_zero _) rfl

section Khovanov

variable {k : Type} [Field k] {K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}
  {c : (Fin m → ℕ) × (Fin m → ℕ)} (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i)

/-- Taking classes is linear. -/
theorem isLinearMap_mk (d : ℤ × ℤ) : IsLinearMap k fun v : K.1.space (cable T c) d => mk c hc d v :=
  ((DirectSum.lof k (ℤ × ℤ) (Supplements.cabledColimitPart K T α ·) (shiftedDegree c d)).comp
    ((Submodule.mkQ _).comp ((DirectSum.lof k (Multiplicity α × (ℤ × ℤ))
      (fun q => K.1.space (cable T q.1.1) q.2) (⟨c, hc⟩, d)).codRestrict _ fun v =>
        Submodule.subset_span ⟨⟨c, hc⟩, d, v, rfl, rfl⟩))).isLinear

/-- Classes of cables are equal in the colimit if they have the same bidegree there and their
difference is a relator. -/
theorem _root_.Supplements.CabledColimitSanity.mk_eq_mk {c' : (Fin m → ℕ) × (Fin m → ℕ)}
    (hc' : ∀ i, (c'.1 i : ℤ) - c'.2 i = α i) {d d' : ℤ × ℤ} {v : K.1.space (cable T c) d}
    {v' : K.1.space (cable T c') d'} (h : shiftedDegree c d = shiftedDegree c' d')
    (hv : cableClass K.1 T ⟨c, hc⟩ d v - cableClass K.1 T ⟨c', hc'⟩ d' v' ∈
      relators K.1 T α (fun _ => IsStrandPermutation K T) fun _ => IsPairInsertion K T) :
    mk c hc d v = mk c' hc' d' v' := by
  have key : ∀ {p q : ℤ × ℤ} (_ : p = q) {x y} (hx : x ∈ Supplements.cableSumPart K T α p)
      (hy : y ∈ Supplements.cableSumPart K T α q), x - y ∈ relators K.1 T α
        (fun _ => IsStrandPermutation K T) (fun _ => IsPairInsertion K T) →
      DirectSum.of (Supplements.cabledColimitPart K T α ·) p (Submodule.Quotient.mk ⟨x, hx⟩) =
        DirectSum.of (Supplements.cabledColimitPart K T α ·) q
          (Submodule.Quotient.mk ⟨y, hy⟩) := by
    rintro p _ rfl x y hx hy hxy
    exact congrArg _ ((Submodule.Quotient.eq _).2 (Submodule.subset_span hxy))
  exact key h _ _ hv

/-- **Permutations of the parallels** keep the class in the colimit, whatever the directions. -/
theorem mk_permutation {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d, Module.End k (K.1.space (cable T c) d)} (hf : IsStrandPermutation K T σ f)
    (d : ℤ × ℤ) (v : K.1.space (cable T c) d) : mk c hc d (f d v) = mk c hc d v :=
  (Supplements.CabledColimitSanity.mk_eq_mk hc hc rfl (.inl ⟨⟨c, hc⟩, σ, f, hf, d, v, rfl⟩)).symm

/-- **Dotted annuli** keep the class in the colimit. -/
theorem mk_insertion {i : Fin m} {φ : ∀ d, K.1.space (cable T c) d →ₗ[k]
      K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2))}
    (hφ : IsPairInsertion K T i φ) (d : ℤ × ℤ) (v : K.1.space (cable T c) d) :
    mk (c.1 + Pi.single i 1, c.2 + Pi.single i 1) (Multiplicity.addPair ⟨c, hc⟩ i).2 (d + (0, 2))
      (φ d v) = mk c hc d v :=
  (Supplements.CabledColimitSanity.mk_eq_mk hc (Multiplicity.addPair ⟨c, hc⟩ i).2
    (shiftedDegree_addPair c d i).symm (.inr ⟨⟨c, hc⟩, i, φ, hφ, d, v, rfl⟩)).symm

/-- **Without its bidegrees** the colimit is the direct sum of the homologies of the cables modulo
the two identifications: permutations keep the shifted bidegree and so do dotted annuli. -/
theorem _root_.Supplements.CabledColimitSanity.exists_equiv_quotient :
    ∃ e : CabledColimit K T α ≃ₗ[k] CableSum K.1 T α ⧸
        Submodule.span k (relators K.1 T α (fun _ => IsStrandPermutation K T)
          fun _ => IsPairInsertion K T),
      ∀ c hc d v, e (mk c hc d v) = Submodule.Quotient.mk (cableClass K.1 T ⟨c, hc⟩ d v) := by
  let F : CabledColimit K T α →ₗ[k] CableSum K.1 T α ⧸ Submodule.span k
      (relators K.1 T α (fun _ => IsStrandPermutation K T) fun _ => IsPairInsertion K T) :=
    DirectSum.toModule k (ℤ × ℤ) _ fun p =>
      Submodule.mapQ _ _ (Supplements.cableSumPart K T α p).subtype
        (Submodule.span_le.2 fun _ hr => Submodule.subset_span hr)
  have hF : ∀ c hc d v,
      F (mk c hc d v) = Submodule.Quotient.mk (cableClass K.1 T ⟨c, hc⟩ d v) := fun c hc d v =>
    DirectSum.toModule_lof k _ _
  let G : CableSum K.1 T α →ₗ[k] CabledColimit K T α :=
    DirectSum.toModule k _ _ fun q => (isLinearMap_mk q.1.2 q.2).mk'
  have hG : ∀ (c : Multiplicity α) d v, G (cableClass K.1 T c d v) = mk c.1 c.2 d v := fun c d v =>
    DirectSum.toModule_lof (φ := fun q : Multiplicity α × (ℤ × ℤ) =>
      (isLinearMap_mk (K := K) (T := T) q.1.2 q.2).mk') k (c, d) v
  have hR : Submodule.span k (relators K.1 T α (fun _ => IsStrandPermutation K T)
      fun _ => IsPairInsertion K T) ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro r (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hG, hG]
      exact (mk_permutation c.2 hf d v).symm
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (hG c d v).trans ((mk_insertion c.2 hφ d v).symm.trans (hG (c.addPair i) _ _).symm)
  refine ⟨.ofLinearMap F (Submodule.liftQ _ G hR)
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v =>
      (congrArg F (hG q.1 q.2 v)).trans (hF _ _ _ _)))
    (DirectSum.linearMap_ext k fun p => Submodule.linearMap_qext _
      (LinearMap.ext_on Submodule.span_span_coe_preimage ?_)), hF⟩
  rintro ⟨_, _⟩ ⟨c, d, v, rfl, rfl⟩
  exact (congrArg (Submodule.liftQ _ G hR) (hF c.1 c.2 d v)).trans (hG c d v)

/-- **The universal property of the colimit.**  Maps of the homologies of all cables that do not
change under permutations of the parallels and dotted annuli are one map of the colimit. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module k M]
    (g : ∀ (c : Multiplicity α) (d : ℤ × ℤ), K.1.space (cable T c.1) d →ₗ[k] M)
    (hP : ∀ (c : Multiplicity α) σ f, IsStrandPermutation K T (c := c.1) σ f →
      ∀ d, g c d ∘ₗ f d = g c d)
    (hQ : ∀ (c : Multiplicity α) i φ, IsPairInsertion K T (c := c.1) i φ →
      ∀ d, g (c.addPair i) (d + (0, 2)) ∘ₗ φ d = g c d) :
    ∃! F : CabledColimit K T α →ₗ[k] M,
      ∀ (c : Multiplicity α) d v, F (mk c.1 c.2 d v) = g c d v := by
  let G : CableSum K.1 T α →ₗ[k] M := DirectSum.toModule k _ M fun q => g q.1 q.2
  have hG : ∀ c d v, G (cableClass K.1 T c d v) = g c d v := fun c d v =>
    (congrArg G (DirectSum.lof_eq_of k _ _ _ _).symm).trans (DirectSum.toModule_lof k _ _)
  obtain ⟨e, he⟩ := Supplements.CabledColimitSanity.exists_equiv_quotient (K := K) (T := T)
    (α := α)
  refine ⟨(Submodule.liftQ _ G (Submodule.span_le.2 ?_)).comp e.toLinearMap, fun c d v =>
    (congrArg _ (he c.1 c.2 d v)).trans (hG c d v), fun F hF => ?_⟩
  · rintro r (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hG, hG]
      exact (LinearMap.congr_fun (hP c σ f hf d) v).symm
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (hG c d v).trans ((LinearMap.congr_fun (hQ c i φ hφ d) v).symm.trans
        (hG (c.addPair i) _ (φ d v)).symm)
  · refine (LinearEquiv.comp_toLinearMap_symm_eq _ _).1 (Submodule.linearMap_qext _
      (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v => ?_))
    refine (congrArg F (e.symm_apply_eq.2 (he q.1.1 q.1.2 q.2 v).symm)).trans ?_
    exact (hF q.1 q.2 v).trans (hG q.1 q.2 v).symm

/-- The part of bidegree `p` of the colimit is spanned by the classes of the cables `L(k⁺, k⁻)` that
have the bidegree `p` after the shift. -/
theorem _root_.Supplements.CabledColimitSanity.gradedPiece_eq_span (p : ℤ × ℤ) :
    gradedPiece K T α p =
      Submodule.span k {y | ∃ c hc d v, shiftedDegree c d = p ∧ y = mk c hc d v} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · let l := (DirectSum.lof k (ℤ × ℤ) (Supplements.cabledColimitPart K T α ·) p).comp
      (Submodule.mkQ _)
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, d, v, rfl, rfl⟩ := hy
      exact Submodule.subset_span ⟨c.1, c.2, d, v, rfl, rfl⟩
    | zero => exact (map_zero l).symm ▸ Submodule.zero_mem _
    | add y z hy hz h h' => exact (map_add l ⟨y, hy⟩ ⟨z, hz⟩).symm ▸ Submodule.add_mem _ h h'
    | smul a y hy h => exact (map_smul l a ⟨y, hy⟩).symm ▸ Submodule.smul_mem _ a h
  · rintro _ ⟨c, hc, d, v, rfl, rfl⟩
    exact ⟨_, rfl⟩

/-- A class of bidegree `d` of the cable with `r i` pairs of opposite parallels and `|α i|` further
ones has the bidegree `d - (0, 2|r| + |α|)` in the colimit. -/
theorem mk_mem_gradedPiece (r : Fin m → ℕ)
    (hc : ∀ i, ((r i + (α i).toNat : ℕ) : ℤ) - (r i + (-α i).toNat : ℕ) = α i) (d : ℤ × ℤ)
    (v : K.1.space (cable T (fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat)) d) :
    mk (fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat) hc d v ∈
      gradedPiece K T α (d.1, d.2 - (2 * ∑ i, (r i : ℤ) + ∑ i, |α i|)) :=
  (Supplements.CabledColimitSanity.gradedPiece_eq_span _).ge
    (Submodule.subset_span ⟨_, hc, d, v, shiftedDegree_pairs r d, rfl⟩)

/-- **The system of cables is directed.**  Every element of bidegree `p` of the colimit is the class
of one element of the homology of one cable `L(r + α⁺, r + α⁻)`, where all `r i` are positive. -/
theorem exists_eq_mk [CharZero k] {p : ℤ × ℤ} {y : CabledColimit K T α}
    (hy : y ∈ gradedPiece K T α p) :
    ∃ r : Fin m → ℕ, (∀ i, 0 < r i) ∧ ∃ hc d v, (d.1, d.2 - (2 * ∑ i, (r i : ℤ) + ∑ i, |α i|)) = p ∧
      y = mk (fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat) hc d v := by
  -- the elements of bidegree `p` from one cable
  let cab (r : Fin m → ℕ) : Multiplicity α :=
    ⟨(fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat), fun i => by
      push_cast
      omega⟩
  let Q (r : Fin m → ℕ) : Set (CabledColimit K T α) :=
    {y | ∃ d v, shiftedDegree (cab r).1 d = p ∧ y = mk (cab r).1 (cab r).2 d v}
  have hQ : Monotone Q := (monotone_iff_forall_covBy Q).2 fun r s h => by
    obtain ⟨i, n, hn, rfl⟩ := Pi.covBy_iff_exists_right_eq.1 h
    obtain rfl := (Nat.covBy_iff_add_one_eq.1 hn).symm
    rintro _ ⟨d, v, hd, rfl⟩
    obtain ⟨φ, hφ, -⟩ := PairInsertionSanity.existsUnique_isPairInsertion K T (cab r).1 i
    have hs : cab (Function.update r i (r i + 1)) = (cab r).addPair i := by
      refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
        rcases eq_or_ne j i with rfl | hj <;>
        simp [cab, Multiplicity.addPair, Lasagna.addPair, *] <;> omega
    show ∃ d v, shiftedDegree (cab _).1 d = p ∧ _ = mk (cab _).1 (cab _).2 d v
    rw [hs]
    exact ⟨d + (0, 2), φ d v, (shiftedDegree_addPair _ d i).trans hd, (mk_insertion _ hφ d v).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, y ∈ Q r := by
    have hdeg : ∀ (c : Multiplicity α) (d : ℤ × ℤ), shiftedDegree c.1 d = p ↔
        d = p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)) := fun c d => sub_eq_iff_eq_add
    rw [Supplements.CabledColimitSanity.gradedPiece_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, d, v, hd, rfl⟩ := hy
      have h : cab (fun i => min (c.1 i) (c.2 i)) = ⟨c, hc⟩ := by
        refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
          have := hc j <;> simp only [cab] <;> omega
      refine ⟨fun i => min (c.1 i) (c.2 i), ?_⟩
      show ∃ d v, shiftedDegree (cab fun i => min (c.1 i) (c.2 i)).1 d = p ∧
        _ = mk (cab _).1 (cab _).2 d v
      rw [h]
      exact ⟨d, v, hd, rfl⟩
    | zero => exact ⟨0, _, 0, (hdeg _ _).2 rfl, (isLinearMap_mk _ _).map_zero.symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, hr⟩ := hy
      obtain ⟨s, hs⟩ := hz
      obtain ⟨d, v, hd, rfl⟩ := hQ (le_sup_left : r ≤ r ⊔ s) hr
      obtain ⟨e, w, he, rfl⟩ := hQ (le_sup_right : s ≤ r ⊔ s) hs
      obtain rfl := ((hdeg _ _).1 hd).trans ((hdeg _ _).1 he).symm
      exact ⟨r ⊔ s, d, v + w, hd, ((isLinearMap_mk _ d).map_add v w).symm⟩
    | smul a y _ hy =>
      obtain ⟨r, d, v, hd, rfl⟩ := hy
      exact ⟨r, d, a • v, hd, ((isLinearMap_mk _ d).map_smul a v).symm⟩
  obtain ⟨d, v, hd, rfl⟩ := hQ (le_add_of_nonneg_right (zero_le_one' (Fin m → ℕ))) hr
  exact ⟨r + 1, fun i => Nat.succ_pos _, (cab (r + 1)).2, d, v,
    (shiftedDegree_pairs (r + 1) d).symm.trans hd, rfl⟩

/-- **The colimit is bigraded**: it is the direct sum of its parts. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal (gradedPiece K T α) := by
  let M := Supplements.cabledColimitPart K T α
  let u (p : ℤ × ℤ) : M p ≃ₗ[k] gradedPiece K T α p :=
    .ofInjective (DirectSum.lof k (ℤ × ℤ) (M ·) p) (DirectSum.of_injective p)
  have h : DirectSum.coeLinearMap (gradedPiece K T α) ∘ₗ
      (DirectSum.congrLinearEquiv u).toLinearMap = LinearMap.id :=
    DirectSum.linearMap_ext k fun p => LinearMap.ext fun x =>
      (congrArg (DirectSum.coeLinearMap _)
        (DirectSum.lmap_lof (fun p => (u p).toLinearMap) p x)).trans
          (DirectSum.coeLinearMap_lof (gradedPiece K T α) p (u p x))
  exact ((DirectSum.congrLinearEquiv u).bijective.of_comp_iff _).1
    (congrArg (fun f : _ →ₗ[k] _ => Function.Bijective f) h ▸ Function.bijective_id)

/-- **A link without components** has one cable, the empty link, and the colimit is its homology in
the same bidegrees. -/
theorem nonempty_gradedPiece_noComponent_equiv
    {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (S : Knot.Tube M)
    (β : Fin 0 → ℤ) (p : ℤ × ℤ) :
    Nonempty (K.1.space emptySphereLink p ≃ₗ[k] gradedPiece K S β p) := by
  have hS : IsEmpty (Strand ((0, 0) : (Fin 0 → ℕ) × (Fin 0 → ℕ))) := ⟨fun a => a.1.elim0⟩
  have hc : cable S (0, 0) = emptySphereLink := OrientedFramedLink.ext
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  rw [← hc]
  let c₀ : Multiplicity β := ⟨(0, 0), fun i => i.elim0⟩
  have hu : ∀ c : Multiplicity β, c = c₀ := fun c => Subsingleton.elim c c₀
  obtain ⟨F, hF, -⟩ := existsUnique_lift (K := K) (T := S) (α := β)
    (M := ⨁ d, K.1.space (cable S c₀.1) d) (fun c d => (hu c).symm ▸
      DirectSum.lof k (ℤ × ℤ) (fun d => K.1.space (cable S c₀.1) d) d)
    (fun c σ f hf d => by
      obtain rfl := hu c
      rw [(StrandPermutationSanity.inTheory_noParallel_iff hS).1 hf]
      rfl)
    fun c i => i.elim0
  let l : K.1.space (cable S (0, 0)) p →ₗ[k] CabledColimit K S β :=
    (isLinearMap_mk c₀.2 p).mk'
  have hl : ∀ v, l v = mk c₀.1 c₀.2 p v := fun v => rfl
  have hinj : Function.Injective l := fun v v' h => by
    exact DirectSum.of_injective p ((hF c₀ p v).symm.trans ((congrArg F h).trans (hF c₀ p v')))
  have hr : LinearMap.range l = gradedPiece K S β p := by
    rw [Supplements.CabledColimitSanity.gradedPiece_eq_span]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨(0, 0), c₀.2, p, v, by simp [shiftedDegree, Prod.mk_zero_zero],
        hl v⟩
    · rintro _ ⟨c, hc, d, v, hd, rfl⟩
      obtain rfl : c = (0, 0) := Subsingleton.elim _ _
      obtain rfl : d = p := by simpa [shiftedDegree, Prod.mk_zero_zero] using hd
      exact ⟨v, hl v⟩
  exact ⟨(LinearEquiv.ofInjective l hinj).trans (LinearEquiv.ofEq _ _ hr)⟩

/-- For a link without components the colimit is one line in bidegree `(0, 0)`. -/
theorem nonempty_gradedPiece_noComponent [CharZero k]
    {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (S : Knot.Tube M)
    (β : Fin 0 → ℤ) : Nonempty (gradedPiece K S β (0, 0) ≃ₗ[k] k) ∧
      ∀ p, p ≠ (0, 0) → gradedPiece K S β p = ⊥ := by
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨e⟩ := nonempty_gradedPiece_noComponent_equiv (K := K) S β (0, 0)
    obtain ⟨f⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one
      ((KhovanovStudies.EmptyLink.finrank_space K.2 (0, 0)).trans (if_pos rfl))
    exact ⟨(f.trans e).symm⟩
  · obtain ⟨e⟩ := nonempty_gradedPiece_noComponent_equiv (K := K) S β p
    have := KhovanovStudies.EmptyLink.subsingleton_space K.2 hp
    exact (Submodule.eq_bot_iff _).2 fun y hy =>
      congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨y, hy⟩) (e.symm 0)))

end Khovanov

section Models

variable {R : Type} [CommRing R]

/-- **A colimit that is not zero.**  In the theory of colourings, if the number of colours is zero
in the ring, the sum of the values of a class at all colourings of the parallels is a map of the
colimit. -/
theorem exists_total {C : Type} [Fintype C] (hC : (Fintype.card C : R) = 0) :
    ∃ t : CableSum (colouringTheory C R) T α →ₗ[R] R,
      (∀ r ∈ relators (colouringTheory C R) T α
          (fun _ => IsStrandPermutation.InTheory (colouringTheory C R) T)
          fun _ => IsPairInsertion.InTheory (colouringTheory C R) T, t r = 0) ∧
        ∀ (c : Multiplicity α) d v, t (cableClass (colouringTheory C R) T c d v) =
          ∑ χ : Strand c.1 → C, values C R _ d v ((colours T).symm χ) := by
  let t : CableSum (colouringTheory C R) T α →ₗ[R] R := DirectSum.toModule R _ R fun q =>
    total T ∘ₗ values C R (cable T q.1.1) q.2
  have ht : ∀ c d v, t (cableClass (colouringTheory C R) T c d v) =
      total T (values C R _ d v) := fun c d v =>
    (congrArg t (DirectSum.lof_eq_of R _ _ _ _).symm).trans (DirectSum.toModule_lof R _ _)
  refine ⟨t, ?_, fun c d v => (ht c d v).trans (total_apply _)⟩
  rintro r (⟨c, σ, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
  · rw [map_sub, sub_eq_zero, ht, ht]
    exact (total_of_isStrandPermutation hC hf d v).symm
  · rw [map_sub, sub_eq_zero]
    exact (ht c d v).trans ((total_of_isPairInsertion hφ d v).symm.trans
      (ht (c.addPair i) _ (φ d v)).symm)

/-- **A colimit that is zero.**  In the theory with rank one in every bidegree the exchange of two
parallels of opposite directions is zero.  A dotted annulus takes every class to a cable with two
such parallels, so the colimit is zero if the link has a component. -/
theorem span_relators_shiftedTheory {N : ℕ} (i : Fin m) :
    Submodule.span R (relators (shiftedTheory R N) T α
      (fun _ => IsStrandPermutation.InTheory (shiftedTheory R N) T)
      fun _ => IsPairInsertion.InTheory (shiftedTheory R N) T) = ⊤ := by
  set S := Submodule.span R (relators (shiftedTheory R N) T α
      (fun _ => IsStrandPermutation.InTheory (shiftedTheory R N) T)
      fun _ => IsPairInsertion.InTheory (shiftedTheory R N) T)
  have key : ∀ (c : Multiplicity α) d v,
      CabledColimit.cableClass (shiftedTheory R N) T (c.addPair i) d v ∈ S := fun c d v => by
    obtain ⟨E, hE⟩ := exists_capCupDiagram T c.1 i
    have hf : ActsBy (shiftedTheory R N) E 1 := fun d v => by
      refine (congrArg (DirectSum.of (fun _ : ℤ × ℤ => R) _) (evaluate_unit E v)).trans ?_
      rw [hE.degree_eq]
      rfl
    have h : _ ∈ S := Submodule.subset_span (.inl ⟨c.addPair i, lastExchange c.1 i, 1 - 1,
      .exchange hE hf, d, v, rfl⟩)
    have h0 : CabledColimit.cableClass (shiftedTheory R N) T (c.addPair i) d
        ((1 - 1 : ∀ d, Module.End R ((shiftedTheory R N).space (cable T (c.addPair i).1) d))
          d v) = 0 := by
      rw [sub_self]
      exact map_zero _
    exact (congrArg (· ∈ S) ((congrArg (fun z => _ - z) h0).trans (sub_zero _))).mp h
  refine (Submodule.eq_top_iff').2 fun z => ?_
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | of q v =>
    obtain ⟨c, d⟩ := q
    obtain ⟨φ, hφ⟩ := PairInsertionSanity.exists_inTheory_iff.2 ⟨(1 : R), isDot_iff.2 rfl⟩
    have h := Submodule.add_mem S (Submodule.subset_span (.inr ⟨c, i, φ, hφ, d, v, rfl⟩))
      (key c _ (φ d v))
    rwa [sub_add_cancel] at h

/-- **Parallels of opposite directions are exchanged too.**  In the theory of colourings, if the
number of colours is invertible in the ring, their exchange makes the colimit of a link with a
component zero. -/
theorem span_relators_colouringTheory {C : Type} [Fintype C] (hC : IsUnit (Fintype.card C : R))
    (i : Fin m) : Submodule.span R (relators (colouringTheory C R) T α
      (fun _ => IsStrandPermutation.InTheory (colouringTheory C R) T)
      fun _ => IsPairInsertion.InTheory (colouringTheory C R) T) = ⊤ := by
  classical
  set S := Submodule.span R (relators (colouringTheory C R) T α
      (fun _ => IsStrandPermutation.InTheory (colouringTheory C R) T)
      fun _ => IsPairInsertion.InTheory (colouringTheory C R) T)
  obtain ⟨w, hw⟩ := hC.exists_right_inv
  refine (Submodule.eq_top_iff').2 fun z => ?_
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | of q v =>
    obtain ⟨c, d⟩ := q
    obtain ⟨φ, hφ, h⟩ := PairInsertionSanity.exists_inTheory_colouringTheory (T := T) (c := c.1)
      (i := i) (x := fun _ : C => w) (by rw [Finset.sum_const, nsmul_eq_mul]; exact hw)
    obtain ⟨E, hE⟩ := exists_capCupDiagram T c.1 i
    obtain ⟨f, hf⟩ := StatementNotions.exists_actsBy (colouringTheory C R) E fun d =>
      hE.degree_eq _ d
    -- the class is in the image of `⌣ ∘ ⌢`
    have hfix : f _ (w • φ d v) = φ d v := eq_of_values_eq (funext fun e => by
      refine (congrFun ((values_eq_of_of_eq (hf _ _)).symm.trans (values_evaluation E _ _)) e).trans
        ((stateSum_capCup hE _ e).trans ((h d v e).trans ?_).symm)
      by_cases he : colours T e (Strand.born c.1 i true) = colours T e (Strand.born c.1 i false)
      · rw [if_pos he, if_pos he]
        have hy : ∀ y, values C R (cable T (addPair c.1 i)) _ (w • φ d v)
            ((colours T).symm (withPairColour c.1 i (colours T e) y)) = w * (w *
              values C R _ d v ((colours T).symm fun a => colours T e (Strand.old i a))) := by
          intro y
          refine (congrFun (map_smul (values C R _ _) w (φ d v)) _).trans
            (congrArg (w * ·) ((h d v _).trans ?_))
          simp only [Equiv.apply_symm_apply, TwoColours.withPairColour_born,
            TwoColours.withPairColour_old, if_true]
        refine ((Finset.sum_congr rfl fun y _ => hy y).trans ?_).symm
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        exact (congrArg (· * _) hw).trans (one_mul _)
      · rw [if_neg he, if_neg he])
    let g : ∀ d, Module.End R ((colouringTheory C R).space (cable T (addPair c.1 i)) d) := 1 - f
    have hex : IsStrandPermutation.InTheory (colouringTheory C R) T (lastExchange c.1 i) g :=
      .exchange hE hf
    have h1 : ∀ p u, cableClass (colouringTheory C R) T (c.addPair i) p (f p u) ∈ S := fun p u => by
      have h : _ ∈ S := Submodule.subset_span (.inl ⟨c.addPair i, _, g, hex, p, u, rfl⟩)
      have e : u - g p u = f p u := sub_sub_cancel u (f p u)
      exact (congrArg (· ∈ S) ((map_sub (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
        (colouringTheory C R).space (cable T q.1.1) q.2) (c.addPair i, p)) u (g p u)).symm.trans
          (congrArg _ e))).mp h
    have h2 : _ ∈ S := Submodule.subset_span (.inr ⟨c, i, φ, hφ, d, v, rfl⟩)
    have h3 := Submodule.add_mem S h2 (h1 _ (w • φ d v))
    rw [hfix] at h3
    exact (congrArg (· ∈ S) (sub_add_cancel _ _)).mp h3

end Models

section Unknot

/-- Sets of parallels of one component with the same number of elements are permuted into each
other. -/
theorem exists_perm_map {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {s t : Finset (Strand c)}
    (h : s.card = t.card) : ∃ σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)),
      s.map (Equiv.sigmaCongrRight σ).toEmbedding = t := by
  let e : Strand c ≃ Fin (c.1 0) ⊕ Fin (c.2 0) := Equiv.uniqueSigma _
  let τ : {x // x ∈ s} ≃ {x // x ∈ t} := Finset.equivOfCardEq h
  let σ (i : Fin 1) : Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)) :=
    (Fin.fin_one_eq_zero i).symm ▸ (e.symm.trans τ.extendSubtype).trans e
  have hσ : ∀ a, Equiv.sigmaCongrRight σ a = τ.extendSubtype a := fun ⟨i, a⟩ => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact e.symm_apply_apply _
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [h])⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact (congrArg (· ∈ t) (hσ x)).mpr (τ.extendSubtype_mem x hx)

variable {k : Type} [Field k] [CharZero k] {K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}

/-- **The unknot with framing `0`.** In every class `α` the colimit has one basis element for every
number `j` of dots, in bidegree `(0, -2 * j)`: the monomial `A₀ ^ (α - j) * A₁ ^ j` in
`k[A₀, A₀⁻¹, A₁]`. -/
theorem exists_basis_unknot : ∃ T : Knot.Tube Knot.SphereTube.greatCircle,
    (∀ t z, (T 0 (t, z)).1 = (√(1 + ‖z‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, z.re, z.im]) ∧
    ∀ α, ∃ b : Module.Basis ℕ k (CabledColimit K T α),
      ∀ j : ℕ, b j ∈ gradedPiece K T α (0, -2 * j) := by
  obtain ⟨T, hT, w, hw⟩ := Supplements.PairInsertionSanity.exists_basis_unknot K
  refine ⟨T, hT, fun α => ?_⟩
  have hd : ∀ c u, ∃ v, w c u = DirectSum.of (fun d => K.1.space (cable T c) d)
      (Supplements.PairInsertionSanity.discDegree u) v := fun c u =>
    ((hw c).1 u).imp fun _ h => h.symm
  have hQ := fun c => (hw c).2.1
  have hP := fun c => (hw c).2.2
  -- the class of an element of the homology of a cable
  let cls (c : Multiplicity α) : (⨁ d, K.1.space (cable T c.1) d) →ₗ[k] CabledColimit K T α :=
    DirectSum.toModule k _ _ fun d => (isLinearMap_mk c.2 d).mk'
  have hcls : ∀ c d v, cls c (DirectSum.of (fun d => K.1.space (cable T c.1) d) d v) =
      mk c.1 c.2 d v := fun c d v =>
    DirectSum.toModule_lof (φ := fun d => (isLinearMap_mk c.2 d).mk') k d v
  -- that of `w c u` depends on the number of elements of `u` only
  have h1 : ∀ (c : Multiplicity α) (u v : Finset (Strand c.1)), u.card = v.card →
      cls c (w c.1 u) = cls c (w c.1 v) := fun c u v h => by
    obtain ⟨σ, rfl⟩ := exists_perm_map h
    obtain ⟨f, hf⟩ := StrandPermutationSanity.exists_isStrandPermutation (K := K) (T := T) σ
    obtain ⟨v, hv⟩ := hd c.1 u
    rw [← hP _ _ _ hf, hv]
    exact (hcls c _ v).trans ((mk_permutation c.2 hf _ v).symm.trans
      ((congrArg (cls c) (DirectSum.lmap_lof f _ v)).trans (hcls c _ _)).symm)
  have h2 : ∀ (t : ℕ) (c : Multiplicity α) (u : Finset (Strand c.1)),
      ∃ v : Finset (Strand ((·.addPair 0)^[t] c).1),
        v.card = u.card ∧ cls _ (w _ v) = cls c (w c.1 u) := by
    intro t
    induction t with
    | zero => exact fun c u => ⟨u, rfl, rfl⟩
    | succ t ih =>
      intro c u
      obtain ⟨v, hv, h⟩ := ih (c.addPair 0) (u.map ⟨Strand.old 0, Strand.old_injective⟩)
      obtain ⟨φ, hφ, -⟩ := PairInsertionSanity.existsUnique_isPairInsertion K T c.1 0
      obtain ⟨x, hx⟩ := hd c.1 u
      refine ⟨v, hv.trans (Finset.card_map _), h.trans ?_⟩
      refine (congrArg (cls (c.addPair 0)) (hQ _ _ hφ u _ x hx).symm).trans ?_
      exact (hcls (c.addPair 0) _ _).trans ((mk_insertion c.2 hφ _ x).trans
        ((congrArg (cls c) hx).trans (hcls c _ x)).symm)
  have h3 : ∀ (c c' : Multiplicity α) (u : Finset (Strand c.1)) (u' : Finset (Strand c'.1)),
      u.card = u'.card → cls c (w c.1 u) = cls c' (w c'.1 u') := fun c c' u u' h => by
    have hit : ∀ (t : ℕ) (c : Multiplicity α), (((·.addPair 0)^[t] c).1.1 0 = c.1.1 0 + t) ∧
        (((·.addPair 0)^[t] c).1.2 0 = c.1.2 0 + t) := fun t => by
      induction t with
      | zero => exact fun c => ⟨rfl, rfl⟩
      | succ t ih =>
        intro c
        refine ⟨(ih (c.addPair 0)).1.trans ?_, (ih (c.addPair 0)).2.trans ?_⟩ <;>
          simp [Multiplicity.addPair, addPair] <;> omega
    have hc : (·.addPair 0)^[c'.1.1 0] c = (·.addPair 0)^[c.1.1 0] c' := by
      have := c.2 0
      have := c'.2 0
      refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
        obtain rfl := Fin.fin_one_eq_zero j
      · rw [(hit _ c).1, (hit _ c').1, add_comm]
      · rw [(hit _ c).2, (hit _ c').2]
        omega
    obtain ⟨v, hv, e⟩ := h2 (c'.1.1 0) c u
    obtain ⟨v', hv', e'⟩ := h2 (c.1.1 0) c' u'
    rw [← e, ← e']
    revert v v'
    rw [hc]
    exact fun v hv e v' hv' e' => h1 _ v v' (hv.trans (h.trans hv'.symm))
  -- this number is a map of the colimit
  let G (c : Multiplicity α) : (⨁ d, K.1.space (cable T c.1) d) →ₗ[k] ℕ →₀ k :=
    Finsupp.lmapDomain k k Finset.card ∘ₗ (w c.1).repr.toLinearMap
  have hG : ∀ c u, G c (w c.1 u) = Finsupp.single u.card 1 := fun c u => by simp [G]
  obtain ⟨F, hF, -⟩ := existsUnique_lift (K := K) (T := T) (α := α)
    (fun c d => G c ∘ₗ DirectSum.lof k _ (fun d => K.1.space (cable T c.1) d) d)
    (fun c σ f hf d => LinearMap.ext fun v => by
      refine (congrArg (G c) (DirectSum.lmap_lof f d v)).symm.trans
        (LinearMap.congr_fun (f := G c ∘ₗ DirectSum.lmap f) (g := G c)
          ((w c.1).ext fun u => ?_) _)
      rw [LinearMap.comp_apply, hP _ _ _ hf, hG, hG, Finset.card_map])
    (fun c i φ hφ d => LinearMap.ext fun v => by
      obtain rfl := Fin.fin_one_eq_zero i
      let ψ (d : ℤ × ℤ) : K.1.space (cable T c.1) d →ₗ[k]
          ⨁ d, K.1.space (cable T (addPair c.1 0)) d :=
        (DirectSum.lof k _ (fun d => K.1.space (cable T (addPair c.1 0)) d) (d + (0, 2))).comp (φ d)
      have hψ : ∀ d v, DirectSum.toModule k _ _ ψ
          (DirectSum.of (fun d => K.1.space (cable T c.1) d) d v) = ψ d v := fun d v =>
        DirectSum.toModule_lof (φ := ψ) k d v
      refine (congrArg (G (c.addPair 0)) (hψ d v)).symm.trans
        (LinearMap.congr_fun (f := G (c.addPair 0) ∘ₗ DirectSum.toModule k _ _ ψ) (g := G c)
          ((w c.1).ext fun u => ?_) _)
      obtain ⟨x, hx⟩ := hd c.1 u
      refine (congrArg (G (c.addPair 0)) ((congrArg (DirectSum.toModule k _ _ ψ) hx).trans
        ((hψ _ x).trans (hQ _ _ hφ u _ x hx)))).trans ((hG (c.addPair 0) _).trans ?_)
      exact (congrArg (fun n => Finsupp.single n (1 : k)) (Finset.card_map _)).trans (hG c u).symm)
  -- every number occurs, so the map is an isomorphism
  have hex : ∀ j : ℕ, ∃ (c : Multiplicity α) (u : Finset (Strand c.1)), u.card = j := fun j => by
    let c : Multiplicity α :=
      ⟨(fun i => j + (α i).toNat, fun i => j + (-α i).toNat), fun i => by push_cast; omega⟩
    obtain ⟨u, -, hu⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Strand c.1)))
      (n := j) (by simp [c]; omega)
    exact ⟨c, u, hu⟩
  choose c u hu using hex
  let P : (ℕ →₀ k) →ₗ[k] CabledColimit K T α :=
    Finsupp.linearCombination k fun j => cls (c j) (w (c j).1 (u j))
  have hPs : ∀ j, P (Finsupp.single j 1) = cls (c j) (w (c j).1 (u j)) := fun j => by simp [P]
  have hPF : P ∘ₗ F = LinearMap.id :=
    (existsUnique_lift (K := K) (T := T) (α := α) (fun c d => (isLinearMap_mk c.2 d).mk')
      (fun c σ f hf d => LinearMap.ext fun v => mk_permutation c.2 hf d v) fun c i φ hφ d =>
        LinearMap.ext fun v => mk_insertion c.2 hφ d v).unique
      (fun c d v => by
        have h : P ∘ₗ G c = cls c := (w c.1).ext fun v => by
          rw [LinearMap.comp_apply, hG c, hPs]
          exact h3 _ _ _ _ (hu _)
        rw [LinearMap.comp_apply, hF]
        exact (LinearMap.congr_fun h _).trans (hcls c d v)) fun c d v => rfl
  have hFP : F ∘ₗ P = LinearMap.id := Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
    have h : F ∘ₗ cls (c j) = G (c j) := DirectSum.linearMap_ext k fun d => LinearMap.ext fun v =>
      (congrArg F (hcls (c j) d v)).trans (hF _ d v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, hPs]
    exact (LinearMap.congr_fun h _).trans ((hG _ _).trans (by rw [hu]; rfl)))
  refine ⟨.ofRepr (.ofLinearMap F P hFP hPF), fun j => ?_⟩
  obtain ⟨v, hv⟩ := hd (c j).1 (u j)
  refine (Supplements.CabledColimitSanity.gradedPiece_eq_span _).ge (Submodule.subset_span
    ⟨(c j).1, (c j).2, _, v, ?_, (hPs j).trans ((congrArg (cls (c j)) hv).trans (hcls _ _ _))⟩)
  rw [Supplements.PairInsertionSanity.discDegree, hu]
  simp [shiftedDegree]

end Unknot

end StatementNotions.CabledColimitSanity

end
