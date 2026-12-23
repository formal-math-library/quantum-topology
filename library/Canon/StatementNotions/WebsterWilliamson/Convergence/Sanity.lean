import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationLimit
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PageExamples
import Canon.StatementNotions.WebsterWilliamson.Convergence.Witnesses.ModuleTerms
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SpectralSequences
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Tests of the convergence of spectral sequences
-/

namespace WebsterWilliamson.ConvergenceSanity

open CategoryTheory Limits SpectralSequence Supplements.WebsterWilliamson

/-- **The spectral sequence of a finite filtration converges.** Let `W` be a finite filtration of an
object of a triangulated category, and `H` a homological functor. -/
theorem convergesTo_spectralSequence {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A]
    [Abelian A] (W : Triangulated.SpectralObject C EInt)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) (H : C ⥤ A) [H.IsHomological] :
    letI := Functor.ShiftSequence.tautological H ℤ
    ConvergesTo ((W.mapHomologicalFunctor H).spectralSequence Abelian.SpectralObject.coreE₁)
      fun n ↦ H.obj ((W.quotient (bot_le : ⊥ ≤ ⊤))⟦n⟧) :=
  SpectralObject.convergesTo_mapHomologicalFunctor W H hW

section Terms

variable {A : Type*} [Category* A] [Abelian A] {r₀ : ℤ} {E : CohomologicalSpectralSequence A r₀}
  {i : ℤ × ℤ} {s : ℤ} (hs : r₀ ≤ s)
  (h : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0)

/-- **The limit of the terms does not depend on the first page** of the sequence. -/
theorem exists_limit_iff_exists_limit {t : ℤ} (ht : r₀ ≤ t)
    (h' : ∀ (r : ℤ) (hr : t ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0) (L : A) :
    (∃ _ : HasLimit (lateTerms E i hs h), Nonempty (limit (lateTerms E i hs h) ≅ L)) ↔
      ∃ _ : HasLimit (lateTerms E i ht h'), Nonempty (limit (lateTerms E i ht h') ≅ L) :=
  exists_limit_lateTerms_iff hs h ht h' L

/-- **The last term.** If the differentials from the term `i` vanish from the page `s` on too, then
the term on this page is the limit. -/
theorem exists_limit_iff_nonempty_iso
    (h' : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d i j = 0) (L : A) :
    (∃ _ : HasLimit (lateTerms E i hs h), Nonempty (limit (lateTerms E i hs h) ≅ L)) ↔
      Nonempty ((E.page s).X i ≅ L) :=
  exists_limit_iff hs h h' rfl L

/-- **Zero.** If all terms of a page are zero, then zero is the only limit. -/
theorem convergesTo_iff_isZero (hE : ∀ i, IsZero ((E.page s).X i)) (X : ℤ → A) :
    ConvergesTo E X ↔ ∀ n, IsZero (X n) := by
  have hd (r : ℤ) (hr : s ≤ r) (i j) : (E.page r).d i j = 0 :=
    (isZero_page E hs (hE i) r hr).eq_of_src _ _
  refine ⟨fun h n ↦ ?_, fun h ↦ convergesTo_of_finite fun n ↦ ?_⟩
  · obtain ⟨F, hF, h₁, h₂, h⟩ := h n
    have he (p : ℤ) : F (p + 1) = F p := by
      obtain ⟨t, ht, h, h'⟩ := h p
      have hj (r : ℤ) (hr : s ≤ r) (j) : (E.page r).d j (p, n - p) = 0 := hd r hr _ _
      obtain ⟨e⟩ := (exists_limit_iff hs hj (fun r hr j ↦ hd r hr _ _) rfl _).1
        ((exists_limit_lateTerms_iff ht h hs hj _).1 h')
      exact eq_of_isZero_cokernel _ ((hE _).of_iso e.symm)
    obtain ⟨h₁, h₂⟩ := eq_top_and_eq_bot hF h₁ h₂ (p := 0) (q := 0) fun i _ ↦ he i
    exact (IsZero.iff_id_eq_zero _).2 (Subobject.mk_eq_bot_iff_zero.1
      ((Subobject.mk_eq_top_of_isIso _).trans (h₁.symm.trans h₂)))
  · have h₀ : (⊤ : Subobject (X n)) = ⊥ := (Subobject.mk_eq_top_of_isIso (𝟙 _)).symm.trans
      (Subobject.mk_eq_bot_iff_zero.2 ((h n).eq_of_src _ _))
    exact ⟨fun _ ↦ ⊤, antitone_const, s, hs, ⟨0, 0, rfl, h₀⟩, fun p ↦
      ⟨fun r hr i ↦ ⟨hd r hr _ _, hd r hr _ _⟩, ⟨(hE _).iso (isZero_cokernel_ofLE _ rfl)⟩⟩⟩

end Terms

section Columns

variable {A : Type*} [Category* A] [Abelian A] (E : CohomologicalSpectralSequence A 1) (X : ℤ → A)

/-- **Finitely many columns.** A spectral sequence with `m` columns converges to the objects with
filtrations of length `m` whose graded pieces are the terms of the page `m`. -/
theorem convergesTo_iff {p m : ℤ} (hm : 1 ≤ m)
    (h : ∀ i, i.1 < p ∨ p + m ≤ i.1 → IsZero ((E.page 1).X i)) : ConvergesTo E X ↔
      ∀ n, ∃ (F : ℤ → Subobject (X n)) (hF : Antitone F), F p = ⊤ ∧ F (p + m) = ⊥ ∧ ∀ i, Nonempty
        ((E.page m).X (i, n - i) ≅ cokernel ((F (i + 1)).ofLE (F i) (hF (lt_add_one i).le))) := by
  have hd {r : ℤ} (hr : m ≤ r) (i j) : (E.page r).d i j = 0 :=
    d_eq_zero E h (hm.trans hr) hr i j
  refine ⟨fun hE n ↦ ?_, fun hE ↦ convergesTo_of_finite fun n ↦ ?_⟩
  · obtain ⟨F, hF, h₁, h₂, hE⟩ := hE n
    have he (i : ℤ) : Nonempty ((E.page m).X (i, n - i) ≅
        cokernel ((F (i + 1)).ofLE (F i) (hF (lt_add_one i).le))) := by
      obtain ⟨s, hs, h, h'⟩ := hE i
      have hj (r : ℤ) (hr : m ≤ r) (j) : (E.page r).d j (i, n - i) = 0 := hd hr _ _
      exact (exists_limit_iff hm hj (fun r hr j ↦ hd hr _ _) rfl _).1
        ((exists_limit_lateTerms_iff hs h hm hj _).1 h')
    obtain ⟨h₁, h₂⟩ := eq_top_and_eq_bot hF h₁ h₂ (p := p) (q := p + m) fun i hi ↦
      eq_of_isZero_cokernel (hF (lt_add_one i).le)
        ((isZero_page E le_rfl (h (i, n - i) hi) _ hm).of_iso (he i).some.symm)
    exact ⟨F, hF, h₁, h₂, he⟩
  · obtain ⟨F, hF, h₁, h₂, he⟩ := hE n
    exact ⟨F, hF, m, hm, ⟨p, p + m, h₁, h₂⟩, fun i ↦
      ⟨fun r hr j ↦ ⟨hd hr _ _, hd hr _ _⟩, he i⟩⟩

/-- **One column.** If only the column `p` is not zero, then its terms are the only limit. -/
theorem convergesTo_iff_nonempty_iso {p : ℤ} (h : ∀ i, i.1 ≠ p → IsZero ((E.page 1).X i)) :
    ConvergesTo E X ↔ ∀ n, Nonempty ((E.page 1).X (p, n - p) ≅ X n) := by
  rw [convergesTo_iff E X (p := p) le_rfl fun i hi ↦ h i (by lia)]
  refine forall_congr' fun n ↦ ⟨fun ⟨F, hF, h₁, h₂, he⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨e₁⟩ := nonempty_cokernel_iso_of_eq_bot (hF (lt_add_one p).le) h₂
    exact (he p).map fun e ↦ e ≪≫ e₁ ≪≫ Subobject.isoOfEq _ _ h₁ ≪≫ asIso (Subobject.arrow ⊤)
  · obtain ⟨F, hF, h₁, h₂, h₃, h₄⟩ := exists_filtration (⊥ : Subobject (X n)) p
    refine ⟨F, hF, h₁, h₂, fun i ↦ ?_⟩
    obtain rfl | hi := eq_or_ne i p
    · obtain ⟨e₁⟩ := nonempty_cokernel_iso_of_eq_bot (hF (lt_add_one i).le) h₂
      exact ⟨e ≪≫ (e₁ ≪≫ Subobject.isoOfEq _ _ h₁ ≪≫ asIso (Subobject.arrow ⊤)).symm⟩
    · refine ⟨(h _ hi).iso (isZero_cokernel_ofLE _ ?_)⟩
      obtain rfl | hi' := eq_or_ne i (p + 1)
      · exact (congrArg F (by lia)).trans (h₃.trans h₂.symm)
      · exact h₄ i hi hi'

/-- **Two columns.** If only the columns `p` and `p + 1` are not zero, then the limits are the
extensions of the terms in the column `p` by those in the column `p + 1` on the second page. -/
theorem convergesTo_iff_shortExact {p : ℤ}
    (h : ∀ i, i.1 ≠ p ∧ i.1 ≠ p + 1 → IsZero ((E.page 1).X i)) : ConvergesTo E X ↔
      ∀ n, ∃ (f : (E.page 2).X (p + 1, n - (p + 1)) ⟶ X n) (g : X n ⟶ (E.page 2).X (p, n - p))
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  rw [convergesTo_iff E X (p := p) one_le_two fun i hi ↦ h i (by lia)]
  refine forall_congr' fun n ↦ ⟨fun ⟨F, hF, h₁, h₂, he⟩ ↦ ?_, fun ⟨f, g, w, hS⟩ ↦ ?_⟩
  · obtain ⟨e₁⟩ := nonempty_cokernel_iso_of_eq_top (hF (lt_add_one p).le) h₁ (F (p + 1)).arrow
      (Subobject.mk_arrow _).symm
    obtain ⟨e₂⟩ := nonempty_cokernel_iso_of_eq_bot (hF (lt_add_one (p + 1)).le)
      ((congrArg F (by lia)).trans h₂)
    obtain ⟨e₃⟩ := he p
    obtain ⟨e₄⟩ := he (p + 1)
    refine ⟨(e₄ ≪≫ e₂).hom ≫ (F (p + 1)).arrow, cokernel.π _ ≫ (e₃ ≪≫ e₁).inv, by simp, ?_⟩
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (e₄ ≪≫ e₂).symm (Iso.refl _)
      (e₃ ≪≫ e₁).symm (by simp) (by simp)) (S₁ := ShortComplex.mk (F (p + 1)).arrow (cokernel.π _)
        (cokernel.condition _)) ⟨ShortComplex.exact_cokernel _⟩
  · have := hS.mono_f
    obtain ⟨F, hF, h₁, h₂, h₃, h₄⟩ := exists_filtration (Subobject.mk f) p
    refine ⟨F, hF, h₁, h₃, fun i ↦ ?_⟩
    obtain rfl | hi := eq_or_ne i p
    · obtain ⟨e⟩ := nonempty_cokernel_iso_of_eq_top (hF (lt_add_one i).le) h₁ f h₂
      exact ⟨(e ≪≫ (cokernelIsCokernel f).coconePointUniqueUpToIso hS.gIsCokernel).symm⟩
    obtain rfl | hi' := eq_or_ne i (p + 1)
    · obtain ⟨e⟩ := nonempty_cokernel_iso_of_eq_bot (hF (lt_add_one (p + 1)).le)
        ((congrArg F (by lia)).trans h₃)
      exact ⟨(e ≪≫ Subobject.isoOfEq _ _ h₂ ≪≫ Subobject.underlyingIso f).symm⟩
    · exact ⟨(isZero_page E le_rfl (h _ ⟨hi, hi'⟩) 2 one_le_two).iso
        (isZero_cokernel_ofLE _ (h₄ i hi hi'))⟩

end Columns

section Modules

universe v

variable {R : Type*} [Ring R] {r₀ : ℤ} (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)

/-- **Modules.** A spectral sequence of modules converges in the sense of Davis and Kirk, *Lecture
notes in algebraic topology*, Definition 9.21, where the limit terms are `eInfty`. -/
theorem convergesTo_iff_nonempty_convergesTo {X : ℤ → ModuleCat.{v} R} :
    ConvergesTo E X ↔ Nonempty (CohomologicalSpectralSequence.ConvergesTo E fun n ↦ X n) := by
  let s (n : ℤ) := ModuleCat.subobjectModule (X n)
  constructor
  · intro h
    choose F hF h₁ h₂ t ht hd _ e using h
    have e' (n p : ℤ) : Nonempty (E.eInfty (p, n - p) ≃ₗ[R] (s n (F n p) ⧸
        (s n (F n (p + 1))).comap (s n (F n p)).subtype)) := by
      obtain ⟨e₁⟩ := nonempty_limit_lateTerms_iso (ht n p) (hd n p)
      obtain ⟨e₂⟩ := nonempty_cokernel_equiv (hF n (lt_add_one p).le) rfl rfl
      exact (e n p).map fun e ↦ (e₁.symm ≪≫ e).toLinearEquiv.trans e₂
    exact ⟨{
      eventually_d_eq_zero p q := ⟨t (p + q) p, fun r hr h ↦ by
        have := hd (p + q) p r h (p - r, q + r - 1)
        rwa [add_sub_cancel_left] at this⟩
      filtration := { piece p n := s n (F n p), anti p q h n := (s n).monotone (hF n h) }
      isConvergent n := ⟨(isLUB_iff_iSup_eq_top (s n)).1 (h₁ n),
        (isGLB_iff_iInf_eq_bot (s n)).1 (h₂ n)⟩
      iso p q := by
        have := (e' (p + q) p).some
        rwa [add_sub_cancel_left] at this }⟩
  · rintro ⟨h⟩ n
    refine ⟨fun p ↦ (s n).symm (h.filtration.piece p n), fun p q hpq ↦
      (s n).symm.monotone (h.filtration.anti hpq n), (isLUB_iff_iSup_eq_top (s n)).2 ?_,
      (isGLB_iff_iInf_eq_bot (s n)).2 ?_, fun p ↦ ?_⟩
    · simpa using (h.isConvergent n).1
    · simpa using (h.isConvergent n).2
    · obtain ⟨t, ht⟩ := h.eventually_d_eq_zero p (n - p)
      have hd (r : ℤ) (hr : max r₀ t ≤ r) (i : ℤ × ℤ) :
          (E.page r ((le_max_left _ _).trans hr)).d i (p, n - p) = 0 := by
        by_cases hi : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i (p, n - p)
        · have h₁ : i.1 + r = p := congrArg Prod.fst hi
          have h₂ : i.2 + (1 - r) = n - p := congrArg Prod.snd hi
          obtain rfl : i = (p - r, n - p + r - 1) := Prod.ext (by lia) (by lia)
          exact ht r ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr)
        · exact (E.page r _).shape _ _ hi
      obtain ⟨e₁⟩ := nonempty_limit_lateTerms_iso (le_max_left _ _) hd
      have e₂ := h.iso p (n - p)
      rw [add_sub_cancel] at e₂
      obtain ⟨e₃⟩ := nonempty_cokernel_equiv ((s n).symm.monotone
        (h.filtration.anti (lt_add_one p).le n)) ((s n).apply_symm_apply _)
        ((s n).apply_symm_apply _)
      exact ⟨_, le_max_left _ _, hd, inferInstance, ⟨e₁ ≪≫ (e₂.trans e₃.symm).toModuleIso⟩⟩

/-- **Spectral sequences with a limit.** A spectral sequence of modules converges to some modules if
and only if the differentials into every term vanish on the late pages. -/
theorem exists_convergesTo_iff : (∃ X, ConvergesTo E X) ↔
    ∀ i, ∃ s, ∀ (r : ℤ) (hr : r₀ ≤ r), s ≤ r → ∀ j, (E.page r).d j i = 0 := by
  constructor
  · rintro ⟨X, hX⟩ ⟨p, q⟩
    obtain ⟨F, hF, -, -, h⟩ := hX (p + q)
    obtain ⟨s, hs, h, -⟩ := h p
    rw [add_sub_cancel_left] at h
    exact ⟨s, fun r _ hr ↦ h r hr⟩
  · intro h
    let I (n : ℤ) := {i : ℤ × ℤ // i.1 + i.2 = n}
    let X (n : ℤ) : ModuleCat.{v} R := .of R (DirectSum (I n) fun i ↦ E.eInfty i)
    let ev {n} (i : I n) : X n →ₗ[R] E.eInfty i.1 := DirectSum.component R _ _ i
    let F (p n : ℤ) : Submodule R (X n) := ⨅ (i : I n) (_ : i.1.1 < p), LinearMap.ker (ev i)
    have hF {p n : ℤ} {x : X n} : x ∈ F p n ↔ ∀ i : I n, i.1.1 < p → ev i x = 0 := by
      simp [F]
    have hev {n : ℤ} (i : I n) (a) : ev i (DirectSum.lof R _ (fun i : I n ↦ E.eInfty i) i a) = a :=
      DirectSum.component.lof_self _ _ _
    have hof {n : ℤ} (i : I n) (a) : DirectSum.lof R _ (fun i : I n ↦ E.eInfty i) i a ∈ F i.1.1 n :=
      hF.2 fun j hj ↦ (DirectSum.component.of _ _ _ _).trans (dif_neg fun h ↦ hj.ne (by rw [h]))
    refine ⟨X, (convergesTo_iff_nonempty_convergesTo E).2 ⟨{
      eventually_d_eq_zero p q := (h (p, q)).imp fun s hs r hr h ↦ hs r hr h _
      filtration := {
        piece := F
        anti p q hpq n x hx := hF.2 fun i hi ↦ hF.1 hx i (hi.trans_le hpq) }
      isConvergent n := ⟨top_le_iff.1 fun x _ ↦ ?_, le_bot_iff.1 fun x hx ↦ ?_⟩
      iso p q := ?_ }⟩⟩
    · induction x using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of i a => exact Submodule.mem_iSup_of_mem _ (hof i a)
      | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    · exact DirectSum.ext_component R fun i ↦
        (hF.1 ((Submodule.mem_iInf _).1 hx (i.1.1 + 1)) i (lt_add_one _)).trans (map_zero _).symm
    · let i : I (p + q) := ⟨(p, q), rfl⟩
      refine (LinearEquiv.trans (Submodule.quotEquivOfEq _ _ ?_)
        (((ev i).comp (F p (p + q)).subtype).quotKerEquivOfSurjective fun a ↦
          ⟨⟨_, hof i a⟩, hev i a⟩)).symm
      ext x
      refine hF.trans ⟨fun h ↦ h i (lt_add_one _), fun h j hj ↦ ?_⟩
      obtain hj | hj := (Int.lt_add_one_iff.1 hj).lt_or_eq
      · exact hF.1 x.2 j hj
      · obtain rfl : j = i := Subtype.ext (Prod.ext hj (by have := j.2; lia))
        exact h

end Modules

/-- **Endless differentials.** A term of a convergent spectral sequence may change on every page. -/
theorem exists_convergesTo_and_d_ne_zero :
    ∃ (E : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 1) (X : ℤ → ModuleCat.{0} ℤ),
      ConvergesTo E X ∧ ∀ (r : ℤ) (hr : 1 ≤ r), (E.page r).d 0 (r, 1 - r) ≠ 0 := by
  obtain ⟨E, hE⟩ := exists_forall_d_ne_zero
  obtain ⟨X, hX⟩ := (exists_convergesTo_iff E).2 fun i ↦ ⟨i.1 + 1, fun r hr h j ↦ by
    obtain rfl | hj := eq_or_ne j 0
    · refine (E.page r).shape _ _ fun h' ↦ ?_
      have : 0 + r = i.1 := congrArg Prod.fst h'
      lia
    · exact (hE r hr).2 _ _ hj⟩
  exact ⟨E, X, hX, fun r hr ↦ (hE r hr).1⟩

/-- **Infinitely many terms of one degree.** A spectral sequence with the term `ℚ` everywhere and
without differentials converges to a vector space of infinite dimension. -/
theorem exists_convergesTo_finsupp :
    ∃ E : CohomologicalSpectralSequence (ModuleCat.{0} ℚ) 1,
      (∀ (r : ℤ) (hr : 1 ≤ r) i, (E.page r).X i = .of ℚ ℚ ∧ ∀ j, (E.page r).d i j = 0) ∧
        ConvergesTo E fun _ ↦ .of ℚ (ℤ →₀ ℚ) := by
  obtain ⟨E, hE⟩ := exists_page fun _ ↦ ModuleCat.of ℚ ℚ
  refine ⟨E, hE, fun n ↦ ?_⟩
  let s := ModuleCat.subobjectModule (ModuleCat.of ℚ (ℤ →₀ ℚ))
  let S (p : ℤ) : Submodule ℚ (ℤ →₀ ℚ) := Finsupp.supported ℚ ℚ (Set.Ici p)
  have hS : Antitone S := fun p q h ↦ Finsupp.supported_mono (Set.Ici_subset_Ici.2 h)
  have hF : Antitone fun p ↦ s.symm (S p) := s.symm.monotone.comp_antitone hS
  refine ⟨fun p ↦ s.symm (S p), hF, (isLUB_iff_iSup_eq_top s).2 ?_,
    (isGLB_iff_iInf_eq_bot s).2 ?_, fun p ↦ ⟨1, le_rfl, fun r hr i ↦ (hE r hr i).2 _,
      (exists_limit_iff le_rfl (fun r hr i ↦ (hE r hr i).2 _)
        (fun r hr j ↦ (hE r hr _).2 _) rfl _).2 ?_⟩⟩
  · simp only [OrderIso.apply_symm_apply]
    refine top_le_iff.1 fun x _ ↦ ?_
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | single i a =>
      exact Submodule.mem_iSup_of_mem i (Finsupp.single_mem_supported ℚ a Set.self_mem_Ici)
  · simp only [OrderIso.apply_symm_apply]
    refine le_bot_iff.1 fun x hx ↦ Finsupp.ext fun i ↦ ?_
    have hi := (Finsupp.mem_supported' ℚ x).1 ((Submodule.mem_iInf _).1 hx (i + 1)) i
    exact hi (by simp)
  · obtain ⟨e⟩ := nonempty_cokernel_equiv (hF (lt_add_one p).le) (s.apply_symm_apply _)
      (s.apply_symm_apply _)
    let ev : S p →ₗ[ℚ] ℚ := (Finsupp.lapply p).comp (S p).subtype
    have hev : Function.Surjective ev := fun a ↦
      ⟨⟨.single p a, Finsupp.single_mem_supported ℚ a Set.self_mem_Ici⟩, Finsupp.single_eq_same⟩
    have hker : (S (p + 1)).comap (S p).subtype = LinearMap.ker ev := by
      ext x
      refine ⟨fun h ↦ (Finsupp.mem_supported' ℚ _).1 h p (by simp), fun h ↦
        (Finsupp.mem_supported' ℚ _).2 fun i hi ↦ ?_⟩
      obtain hi | rfl := (Int.lt_add_one_iff.1 (not_le.1 hi)).lt_or_eq
      · exact (Finsupp.mem_supported' ℚ _).1 x.2 i (not_le.2 hi)
      · exact h
    rw [(hE 1 le_rfl _).1]
    exact ⟨(e.trans ((Submodule.quotEquivOfEq _ _ hker).trans
      (ev.quotKerEquivOfSurjective hev))).symm.toModuleIso⟩

end WebsterWilliamson.ConvergenceSanity
