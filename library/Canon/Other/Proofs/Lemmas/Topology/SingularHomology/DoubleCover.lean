import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.Homotopy.Lifting

/-!
# First homology of a double cover

The transfer of a double cover with deck involution `σ` goes back from the first homology of the
base. Where a chain of degree two with boundary divisible by two is a boundary up to a multiple of
two, as on an open surface, it is injective modulo two, so twice the rank downstairs is at most
one more than that upstairs. As `1 + σ` factors through the base, its rank is bounded likewise.

## Main results

* `Canon.IsDeckInvolution.reducedMap_transfer`
* `Canon.IsDeckInvolution.two_mul_finrank_range_le`
-/

noncomputable section

open Set Function Module

namespace Canon

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]

/-- A covering map of degree two and its deck involution. -/
structure IsDeckInvolution (π : C(X, Q)) (σ : C(X, X)) : Prop where
  isCoveringMap : IsCoveringMap π
  surjective : Surjective π
  apply_eq_iff : ∀ a b, π a = π b ↔ b = a ∨ b = σ a
  apply_ne : ∀ a, σ a ≠ a

namespace IsDeckInvolution

variable {π : C(X, Q)} {σ : C(X, X)} (h : IsDeckInvolution π σ) {n : ℕ}

include h

lemma apply_apply (a : X) : σ (σ a) = a := by
  have h1 : π (σ a) = π a := ((h.apply_eq_iff a _).2 (.inr rfl)).symm
  have h2 : π (σ (σ a)) = π (σ a) := ((h.apply_eq_iff (σ a) _).2 (.inr rfl)).symm
  exact ((h.apply_eq_iff a _).1 (h2.trans h1).symm).resolve_right (h.apply_ne _)

lemma comp_involution : π.comp σ = π :=
  ContinuousMap.ext fun a => ((h.apply_eq_iff a _).2 (.inr rfl)).symm

lemma existsUnique_lift (ρ : SingularSimplex Q n) {a : X}
    (ha : π a = ρ (stdSimplex.vertex 0)) :
    ∃! l : SingularSimplex X n, l (stdSimplex.vertex 0) = a ∧ π ∘ l = ρ :=
  h.isCoveringMap.existsUnique_continuousMap_lifts ρ _ a ha

lemma exists_lift (ρ : SingularSimplex Q n) : ∃ l : SingularSimplex X n, π.comp l = ρ := by
  obtain ⟨a, ha⟩ := h.surjective (ρ (stdSimplex.vertex 0))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := h.existsUnique_lift ρ ha
  exact ⟨l, ContinuousMap.ext (congrFun hl)⟩

/-- A chosen lift of a simplex. -/
def lift (ρ : SingularSimplex Q n) : SingularSimplex X n := (h.exists_lift ρ).choose

lemma comp_lift (ρ : SingularSimplex Q n) : π.comp (h.lift ρ) = ρ := (h.exists_lift ρ).choose_spec

lemma eq_lift_or (l : SingularSimplex X n) :
    l = h.lift (π.comp l) ∨ l = σ.comp (h.lift (π.comp l)) := by
  set ρ := π.comp l
  set v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  have hv : π (h.lift ρ v) = π (l v) := DFunLike.congr_fun (h.comp_lift ρ) v
  obtain ⟨m, -, hm⟩ := h.existsUnique_lift ρ (a := l v) rfl
  have hl := hm l ⟨rfl, rfl⟩
  rcases (h.apply_eq_iff _ _).1 hv with e | e
  · exact .inl (hl.trans (hm _ ⟨e.symm, congrArg DFunLike.coe (h.comp_lift ρ)⟩).symm)
  · refine .inr (hl.trans (hm _ ⟨e.symm, ?_⟩).symm)
    funext t
    exact (DFunLike.congr_fun h.comp_involution _).trans (DFunLike.congr_fun (h.comp_lift ρ) t)

lemma involution_comp_comp (l : SingularSimplex X n) : σ.comp (σ.comp l) = l :=
  ContinuousMap.ext fun t => h.apply_apply (l t)

/-- The chain of chosen lifts. -/
def liftChain (n : ℕ) : singularChains Q n →+ singularChains X n :=
  evalChain fun ρ => (h.lift ρ).toChain

/-- The transfer: the sum of the two lifts. -/
def transferChain (n : ℕ) : singularChains Q n →+ singularChains X n :=
  h.liftChain n + (pushChain σ n).comp (h.liftChain n)

lemma pushChain_liftChain (c : singularChains Q n) : pushChain π n (h.liftChain n c) = c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (pushChain π n).comp (h.liftChain n))
    (g := AddMonoidHom.id _) fun ρ => by
      simp [liftChain, h.comp_lift ρ]) c

lemma pushChain_involution (c : singularChains X n) :
    pushChain π n (pushChain σ n c) = pushChain π n c := by
  rw [← pushChain_comp, h.comp_involution]

lemma pushChain_transferChain (c : singularChains Q n) :
    pushChain π n (h.transferChain n c) = 2 • c := by
  simp [transferChain, h.pushChain_involution, h.pushChain_liftChain, two_nsmul]

lemma transferChain_pushChain (c : singularChains X n) :
    h.transferChain n (pushChain π n c) = c + pushChain σ n c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (h.transferChain n).comp (pushChain π n))
    (g := AddMonoidHom.id _ + pushChain σ n) fun l => by
      simp only [transferChain, liftChain, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
        pushChain_toChain, evalChain_toChain, AddMonoidHom.id_apply]
      rcases h.eq_lift_or l with e | e
      · rw [← e]
      · rw [show σ.comp (h.lift (π.comp l)) = l from e.symm, add_comm]
        congr 2
        conv_rhs => rw [e, h.involution_comp_comp]) c

lemma singularBoundary_transferChain (c : singularChains Q (n + 1)) :
    singularBoundary X n (h.transferChain (n + 1) c) =
      h.transferChain n (singularBoundary Q n c) := by
  conv_rhs => rw [← h.pushChain_liftChain c, ← pushChain_singularBoundary,
    h.transferChain_pushChain]
  simp [transferChain, pushChain_singularBoundary]

/-- Every chain is the lift of one plus the image of a lift under the involution. -/
lemma exists_eq_lift_add (c : singularChains X n) :
    ∃ u v, c = h.liftChain n u + pushChain σ n (h.liftChain n v) := by
  let H := (AddMonoidHom.coprod (h.liftChain n) ((pushChain σ n).comp (h.liftChain n))).range
  suffices c ∈ H by
    obtain ⟨⟨u, v⟩, e⟩ := this
    exact ⟨u, v, e.symm⟩
  refine chainsOf_le (P := fun _ => True) (H := H) (fun l _ => ?_)
    (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  rcases h.eq_lift_or l with e | e
  · exact ⟨(SingularSimplex.toChain (π.comp l), 0), by simp [liftChain, ← e]⟩
  · exact ⟨(0, SingularSimplex.toChain (π.comp l)), by simp [liftChain, ← e]⟩

/-- A chain whose image is divisible by two is a transfer up to a multiple of two. -/
lemma exists_eq_transfer_add {c : singularChains X n} {b : singularChains Q n}
    (hc : pushChain π n c = 2 • b) : ∃ u e, c = h.transferChain n u + 2 • e := by
  obtain ⟨u, v, rfl⟩ := h.exists_eq_lift_add c
  rw [map_add, h.pushChain_liftChain, h.pushChain_involution, h.pushChain_liftChain] at hc
  refine ⟨u, pushChain σ n (h.liftChain n (b - u)), ?_⟩
  rw [transferChain, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    show v = 2 • b - u from eq_sub_of_add_eq' hc, map_sub, map_sub, map_sub, map_sub, map_nsmul,
    map_nsmul]
  abel

/-- A chain with image zero is the difference of a chain and its image under the involution. -/
lemma exists_eq_sub_involution {c : singularChains X n} (hc : pushChain π n c = 0) :
    ∃ d, c = d - pushChain σ n d := by
  obtain ⟨u, v, rfl⟩ := h.exists_eq_lift_add c
  rw [map_add, h.pushChain_liftChain, h.pushChain_involution, h.pushChain_liftChain] at hc
  refine ⟨h.liftChain n u, ?_⟩
  rw [eq_neg_of_add_eq_zero_right hc, map_neg, map_neg, sub_eq_add_neg]

/-- A transfer divisible by two comes from a chain divisible by two. -/
lemma exists_eq_two_nsmul {u : singularChains Q n} {e : singularChains X n}
    (he : h.transferChain n u = 2 • e) : ∃ v, u = 2 • v := by
  classical
  let r : singularChains X n →+ singularChains Q n :=
    evalChain fun l => if l = h.lift (π.comp l) then SingularSimplex.toChain (π.comp l) else 0
  refine ⟨r e, ?_⟩
  rw [← map_nsmul r, ← he]
  refine DFunLike.congr_fun (singularChains_addHom_ext (f := AddMonoidHom.id _)
    (g := r.comp (h.transferChain n)) fun ρ => ?_) u
  have hπ : π.comp (σ.comp (h.lift ρ)) = ρ := by
    rw [← ContinuousMap.comp_assoc, h.comp_involution, h.comp_lift]
  simp only [r, transferChain, liftChain, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.add_apply, evalChain_toChain, map_add, pushChain_toChain, h.comp_lift, hπ,
    if_true]
  rw [if_neg fun e' => h.apply_ne _ (DFunLike.congr_fun e' (stdSimplex.vertex 0)), add_zero]

/-- The transfer on first homology. -/
def transfer : ReducedHomology Q 1 →+ ReducedHomology X 1 :=
  QuotientAddGroup.map _ _ (((h.transferChain 1).comp (reducedCycles Q 1).subtype).codRestrict _
    fun z => show singularBoundary X 0 (h.transferChain 1 z.1) = 0 by
      rw [h.singularBoundary_transferChain, show singularBoundary Q 0 z.1 = 0 from z.2, map_zero])
    fun z hz => by
      obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 hz
      exact mem_reducedBoundaries.2 ⟨h.transferChain 2 w, by
        rw [h.singularBoundary_transferChain, hw]; rfl⟩

lemma transfer_reducedMap (a : ReducedHomology X 1) :
    h.transfer (reducedMap π 1 a) = a + reducedMap σ 1 a := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add]
  exact congrArg reducedClass (Subtype.ext (h.transferChain_pushChain z.1))

lemma reducedMap_transfer (b : ReducedHomology Q 1) :
    reducedMap π 1 (h.transfer b) = 2 • b := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective b
  rw [← map_nsmul]
  exact congrArg reducedClass (Subtype.ext (h.pushChain_transferChain z.1))

/-- The image of the first homology upstairs misses at most one class modulo itself. -/
lemma exists_sub_mem_range [PathConnectedSpace X] :
    ∃ b₀, ∀ b, b ∈ (reducedMap π 1).range ∨ b - b₀ ∈ (reducedMap π 1).range := by
  let x : X := PathConnectedSpace.nonempty.some
  let P (a : X) : singularChains X 0 :=
    SingularSimplex.toChain (ContinuousMap.const _ a : SingularSimplex X 0)
  have hP : ∀ a, pushChain σ 0 (P a) = P (σ a) := fun a => pushChain_toChain _ _
  obtain ⟨e₀, he₀⟩ := exists_boundary_eq_of_chainAugmentation_eq_zero
    (c := P x - pushChain σ 0 (P x)) (by rw [map_sub, chainAugmentation_pushChain, sub_self])
  have hz₀ : singularBoundary Q 0 (pushChain π 1 e₀) = 0 := by
    rw [← pushChain_singularBoundary, he₀, map_sub, h.pushChain_involution, sub_self]
  -- a cycle downstairs lifts to a chain whose boundary is `d - σ d`; its parity decides
  have key : ∀ (c : singularChains X 1) (d : singularChains X 0) (j : ℤ),
      singularBoundary X 0 c = d - pushChain σ 0 d → chainAugmentation X d = 2 * j →
      ∀ hz, reducedClass (⟨pushChain π 1 c, hz⟩ : reducedCycles Q 1) ∈ (reducedMap π 1).range := by
    intro c d j hc hj hz
    obtain ⟨e, he⟩ := exists_boundary_eq_of_chainAugmentation_eq_zero
      (c := d - j • (P x + P (σ x))) (by simp [hj, P]; ring)
    have hcyc : singularBoundary X 0 (c - (e - pushChain σ 1 e)) = 0 := by
      rw [map_sub, map_sub, ← pushChain_singularBoundary, he, hc, map_sub, map_zsmul, map_add, hP,
        hP, h.apply_apply]
      abel_nf
    refine ⟨reducedClass ⟨c - (e - pushChain σ 1 e), hcyc⟩, ?_⟩
    rw [reducedMap_reducedClass]
    refine congrArg reducedClass (Subtype.ext ?_)
    show pushChain π 1 (c - (e - pushChain σ 1 e)) = pushChain π 1 c
    rw [map_sub, map_sub, h.pushChain_involution, sub_self, sub_zero]
  refine ⟨reducedClass ⟨_, hz₀⟩, fun b => ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := reducedClass_surjective b
  obtain ⟨d, hd⟩ := h.exists_eq_sub_involution (c := singularBoundary X 0 (h.liftChain 1 z)) (by
    rw [pushChain_singularBoundary, h.pushChain_liftChain]; exact hz)
  rcases Int.even_or_odd (chainAugmentation X d) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine .inl ?_
    have := key _ d j hd (by omega) (by rw [h.pushChain_liftChain]; exact hz)
    simpa [h.pushChain_liftChain] using this
  · refine .inr ?_
    obtain ⟨a, ha⟩ := key (h.liftChain 1 z - e₀) (d - P x) j
      (by rw [map_sub, hd, he₀, map_sub]; abel)
      (by simp [P, hj])
      (by show singularBoundary Q 0 _ = 0
          rw [map_sub, h.pushChain_liftChain, map_sub, hz₀, show singularBoundary Q 0 z = 0 from hz,
            sub_zero])
    refine ⟨a, ha.trans ((congrArg reducedClass (Subtype.ext ?_)).trans (map_sub reducedClass _ _))⟩
    show pushChain π 1 (h.liftChain 1 z - e₀) = z - pushChain π 1 e₀
    rw [map_sub, h.pushChain_liftChain]

/-- The first homology of the base is finitely generated with that upstairs. -/
lemma finite_reducedHomology [PathConnectedSpace X] [Module.Finite ℤ (ReducedHomology X 1)] :
    Module.Finite ℤ (ReducedHomology Q 1) := by
  obtain ⟨b₀, hb₀⟩ := h.exists_sub_mem_range
  refine Module.Finite.of_surjective
    ((reducedMap π 1).toIntLinearMap.coprod (LinearMap.toSpanSingleton ℤ _ b₀)) fun b => ?_
  rcases hb₀ b with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨(a, 0), by simp [ha]⟩
  · exact ⟨(a, 1), by simp [ha]⟩

/-- If on the base a chain of degree two with boundary divisible by two is a boundary up to a
multiple of two, a transfer divisible by two comes from a class divisible by two. -/
lemma exists_eq_two_nsmul_of_transfer
    (htop : ∀ (w : singularChains Q 2) (u : singularChains Q 1),
      singularBoundary Q 1 w = 2 • u → ∃ a b, w = singularBoundary Q 2 a + 2 • b)
    {b : ReducedHomology Q 1} {a : ReducedHomology X 1} (hb : h.transfer b = 2 • a) :
    ∃ b', b = 2 • b' := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective b
  obtain ⟨y, rfl⟩ := reducedClass_surjective a
  rw [← map_nsmul, ← sub_eq_zero] at hb
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 ((map_sub _ _ _).trans hb)
  have hw' : singularBoundary X 1 w = h.transferChain 1 z.1 - 2 • y.1 := hw
  obtain ⟨t, s, hts⟩ := htop (pushChain π 2 w) (z.1 - pushChain π 1 y.1) (by
    rw [← pushChain_singularBoundary, hw', map_sub, map_nsmul, h.pushChain_transferChain,
      nsmul_sub])
  obtain ⟨u, e, hue⟩ := h.exists_eq_transfer_add
    (c := w - singularBoundary X 2 (h.liftChain 3 t)) (b := s) (by
      rw [map_sub, pushChain_singularBoundary, h.pushChain_liftChain, hts, add_sub_cancel_left])
  have hd := congrArg (singularBoundary X 1) hue
  rw [map_sub, singularBoundary_boundary, sub_zero, hw', map_add, h.singularBoundary_transferChain,
    map_nsmul] at hd
  obtain ⟨v, hv⟩ := h.exists_eq_two_nsmul (u := z.1 - singularBoundary Q 1 u)
    (e := y.1 + singularBoundary X 1 e) (by
      rw [map_sub, nsmul_add, sub_eq_iff_eq_add.1 hd]; abel)
  have hv0 : singularBoundary Q 0 v = 0 := eq_zero_of_nsmul_eq_zero (m := 2) (by
    rw [← map_nsmul, ← hv, map_sub, singularBoundary_boundary, sub_zero]; exact z.2)
  refine ⟨reducedClass ⟨v, hv0⟩, ?_⟩
  rw [← map_nsmul]
  refine reducedClass_eq_of_sub_eq (w := u) ?_
  show singularBoundary Q 1 u = z.1 - 2 • v
  rw [← hv, sub_sub_cancel]

omit h in
/-- Reduction modulo two of a free abelian group of finite rank. -/
lemma exists_reduction (A : Type) [AddCommGroup A] [Module.Finite ℤ A] [Module.Free ℤ A] :
    ∃ r : A →+ (Fin (finrank ℤ A) → ZMod 2), Surjective r ∧ ∀ a, r a = 0 ↔ ∃ b, a = 2 • b := by
  let B := (Module.finBasis ℤ A).equivFun.toAddEquiv
  let c : (Fin (finrank ℤ A) → ℤ) →+ (Fin (finrank ℤ A) → ZMod 2) :=
    (Int.castAddHom (ZMod 2)).compLeft _
  refine ⟨c.comp B.toAddMonoidHom, fun v => ?_, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · choose k hk using fun i => ZMod.intCast_surjective (v i)
    exact ⟨B.symm k, by ext i; simp [c, hk]⟩
  · have hd : ∀ i, ∃ k, B a i = 2 * k := fun i => by
      simpa [dvd_def] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun ha i)
    choose k hk using hd
    exact ⟨B.symm k, B.injective (funext fun i => by simp [hk])⟩
  · rintro ⟨b, rfl⟩
    rw [map_nsmul, ZModModule.char_nsmul_eq_zero]

/-- Twice the rank of the first homology of the base is at most one more than upstairs. -/
theorem two_mul_finrank_le [PathConnectedSpace X] [Module.Finite ℤ (ReducedHomology X 1)]
    [Module.IsTorsionFree ℤ (ReducedHomology X 1)]
    [Module.IsTorsionFree ℤ (ReducedHomology Q 1)]
    (htop : ∀ (w : singularChains Q 2) (u : singularChains Q 1),
      singularBoundary Q 1 w = 2 • u → ∃ a b, w = singularBoundary Q 2 a + 2 • b) :
    2 * finrank ℤ (ReducedHomology Q 1) ≤ finrank ℤ (ReducedHomology X 1) + 1 := by
  obtain ⟨b₀, hb₀⟩ := h.exists_sub_mem_range
  have := h.finite_reducedHomology
  obtain ⟨rX, hrX, hkX⟩ := exists_reduction (ReducedHomology X 1)
  obtain ⟨rQ, hrQ, hkQ⟩ := exists_reduction (ReducedHomology Q 1)
  have hf : rX.ker ≤ (rQ.comp (reducedMap π 1)).ker := fun a ha => by
    obtain ⟨a', rfl⟩ := (hkX a).1 ha
    exact (hkQ _).2 ⟨reducedMap π 1 a', map_nsmul _ _ _⟩
  have ht : rQ.ker ≤ (rX.comp h.transfer).ker := fun b hb => by
    obtain ⟨b', rfl⟩ := (hkQ b).1 hb
    exact (hkX _).2 ⟨h.transfer b', map_nsmul _ _ _⟩
  let f := (AddMonoidHom.liftOfSurjective rX hrX ⟨_, hf⟩).toZModLinearMap 2
  let t := (AddMonoidHom.liftOfSurjective rQ hrQ ⟨_, ht⟩).toZModLinearMap 2
  have hfa : ∀ a, f (rX a) = rQ (reducedMap π 1 a) := fun a =>
    AddMonoidHom.liftOfRightInverse_comp_apply rX _ (rightInverse_surjInv hrX) ⟨_, hf⟩ a
  have hta : ∀ b, t (rQ b) = rX (h.transfer b) := fun b =>
    AddMonoidHom.liftOfRightInverse_comp_apply rQ _ (rightInverse_surjInv hrQ) ⟨_, ht⟩ b
  have htinj : LinearMap.ker t = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    obtain ⟨b, rfl⟩ := hrQ v
    rw [hta] at hv
    obtain ⟨a, ha⟩ := (hkX _).1 hv
    exact (hkQ _).2 (h.exists_eq_two_nsmul_of_transfer htop ha)
  have hle : LinearMap.range t ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨b, rfl⟩ := hrQ v
    rw [LinearMap.mem_ker, hta, hfa, h.reducedMap_transfer, map_nsmul,
      ZModModule.char_nsmul_eq_zero]
  have htop' : (LinearMap.range f ⊔ Submodule.span (ZMod 2) {rQ b₀}) = ⊤ :=
    eq_top_iff.2 fun v _ => by
      obtain ⟨b, rfl⟩ := hrQ v
      rcases hb₀ b with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact Submodule.mem_sup_left ⟨rX a, by rw [hfa, ha]⟩
      · refine Submodule.mem_sup.2 ⟨_, ⟨rX a, rfl⟩, rQ b₀, Submodule.mem_span_singleton_self _, ?_⟩
        rw [hfa, ha, ← map_add, sub_add_cancel]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_add_finrank_ker t
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
    (Submodule.span (ZMod 2) {rQ b₀})
  have h5 := finrank_span_le_card (R := ZMod 2) ({rQ b₀} : Set (Fin _ → ZMod 2))
  rw [htinj, finrank_bot] at h3
  rw [htop', finrank_top] at h4
  simp only [Module.finrank_pi, Fintype.card_fin, Set.toFinset_singleton,
    Finset.card_singleton] at h1 h3 h4 h5
  omega

/-- The classes `a + σ a` span a group of at most half the rank upstairs, rounded up. -/
theorem two_mul_finrank_range_le [PathConnectedSpace X] [Module.Finite ℤ (ReducedHomology X 1)]
    [Module.IsTorsionFree ℤ (ReducedHomology X 1)]
    [Module.IsTorsionFree ℤ (ReducedHomology Q 1)]
    (htop : ∀ (w : singularChains Q 2) (u : singularChains Q 1),
      singularBoundary Q 1 w = 2 • u → ∃ a b, w = singularBoundary Q 2 a + 2 • b) :
    2 * finrank ℤ (LinearMap.range
        (LinearMap.id + (reducedMap σ 1).toIntLinearMap :
          ReducedHomology X 1 →ₗ[ℤ] ReducedHomology X 1)) ≤
      finrank ℤ (ReducedHomology X 1) + 1 := by
  have hQ := h.two_mul_finrank_le htop
  have := h.finite_reducedHomology
  have hle : LinearMap.range (LinearMap.id + (reducedMap σ 1).toIntLinearMap :
      ReducedHomology X 1 →ₗ[ℤ] ReducedHomology X 1) ≤
        LinearMap.range h.transfer.toIntLinearMap := by
    rintro _ ⟨a, rfl⟩
    exact ⟨reducedMap π 1 a, h.transfer_reducedMap a⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_le h.transfer.toIntLinearMap
  omega

end IsDeckInvolution

end Canon

end
