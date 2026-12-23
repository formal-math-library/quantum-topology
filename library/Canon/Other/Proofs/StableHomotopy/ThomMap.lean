import Canon.Other.Proofs.StableHomotopy.MadsenTillmann

/-!
# Maps of Madsen–Tillmann spectra

A homomorphism over an inclusion of coordinates that fixes the new coordinates induces a map of
Madsen–Tillmann spectra: the frame is completed by the new coordinate vectors.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Filter
open scoped unitInterval

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A vector of the smaller coordinates in the larger ones. -/
def pushVector (e : ι ↪ ι') {q : ℕ} (w : Ambient ι q) : Ambient ι' q :=
  Sum.elim (Function.extend e (w ∘ Sum.inl) 0) (w ∘ Sum.inr)

omit [DecidableEq ι] [DecidableEq ι'] in
theorem sum_pushVector_mul (e : ι ↪ ι') {q : ℕ} (u v : Ambient ι q) :
    ∑ k, pushVector e u k * pushVector e v k = ∑ k, u k * v k := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  refine (Fintype.sum_of_injective e e.injective _ _ (fun a ha => ?_) fun i => ?_).symm
  · simp only [pushVector, Sum.elim_inl]
    rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => ha ⟨i, hi⟩]
    simp
  · simp [pushVector, e.injective.extend_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem continuous_pushVector (e : ι ↪ ι') {q : ℕ} :
    Continuous (pushVector e : Ambient ι q → Ambient ι' q) := by
  refine continuous_pi fun k => ?_
  rcases k with a | a
  · by_cases h : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := h
      simpa [pushVector, e.injective.extend_apply] using continuous_apply (Sum.inl i)
    · simpa [pushVector, Function.extend_apply' _ _ _ h] using continuous_const
  · simpa [pushVector] using continuous_apply (Sum.inr a)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem isClosedEmbedding_pushVector (e : ι ↪ ι') {q : ℕ} :
    IsClosedEmbedding (pushVector e : Ambient ι q → Ambient ι' q) :=
  Function.LeftInverse.isClosedEmbedding (f := fun w' k => w' (k.map e id))
    (fun w => funext fun k => by rcases k with a | a <;> simp [pushVector, e.injective.extend_apply])
    (continuous_pi fun _ => continuous_apply _) (continuous_pushVector e)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
theorem continuous_pushPoint (e : ι ↪ ι') {q : ℕ} :
    Continuous (OnePoint.map (pushVector e : Ambient ι q → Ambient ι' q)) := by
  refine OnePoint.continuous_map (continuous_pushVector e) ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact (isClosedEmbedding_pushVector e).tendsto_cocompact

/-- A frame completed by the coordinate vectors outside the image. -/
def Frame.complete (e : ι ↪ ι') {q : ℕ} (f : Frame ι q) : Frame ι' q :=
  ⟨Function.extend e (fun i => pushVector e (f.1 i))
      (fun a => Sum.elim (fun b => if a = b then 1 else 0) 0), fun a b => by
    by_cases ha : ∃ i, e i = a <;> by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      simp only [e.injective.extend_apply]
      rw [sum_pushVector_mul, f.2]
      simp [e.injective.eq_iff]
    · obtain ⟨i, rfl⟩ := ha
      rw [e.injective.extend_apply, Function.extend_apply' _ _ _ hb,
        if_neg fun h => hb ⟨i, h⟩, Fintype.sum_sum_type]
      simp [pushVector, Function.extend_apply' _ _ _ hb]
    · obtain ⟨j, rfl⟩ := hb
      rw [e.injective.extend_apply, Function.extend_apply' _ _ _ ha,
        if_neg fun h => ha ⟨j, h.symm⟩, Fintype.sum_sum_type]
      simp [pushVector, Function.extend_apply' _ _ _ ha]
    · rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hb, Fintype.sum_sum_type]
      simp⟩

theorem Frame.continuous_complete (e : ι ↪ ι') {q : ℕ} :
    Continuous (Frame.complete e : Frame ι q → Frame ι' q) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := h
    simp only [e.injective.extend_apply]
    exact (continuous_pushVector e).comp (continuous_pi (Frame.continuous_coord i))
  · simp only [Function.extend_apply' _ _ _ h]
    exact continuous_const

/-- The matrix `B` is `A` on the image of `e` and the identity outside it. -/
def ExtendsMatrix (e : ι ↪ ι') (A : Matrix ι ι ℝ) (B : Matrix ι' ι' ℝ) : Prop :=
  (∀ i j, B (e i) (e j) = A i j) ∧
    ∀ a b, (a ∉ Set.range e ∨ b ∉ Set.range e) → B a b = if a = b then 1 else 0

theorem Frame.complete_smul {e : ι ↪ ι'} {q : ℕ} {A : Matrix.orthogonalGroup ι ℝ}
    {B : Matrix.orthogonalGroup ι' ℝ}
    (h : ExtendsMatrix e (A : Matrix ι ι ℝ) (B : Matrix ι' ι' ℝ)) (f : Frame ι q) :
    Frame.complete e (A • f) = B • Frame.complete e f := by
  refine Subtype.ext (funext fun a => ?_)
  rw [Frame.smul_coe]
  simp only [Frame.complete]
  by_cases ha : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := ha
    have hs : ∑ b, (B : Matrix ι' ι' ℝ) (e i) b • (Function.extend e
        (fun i => pushVector e (f.1 i))
        (fun a => Sum.elim (fun b => if a = b then 1 else 0) 0) b : Ambient ι' q) =
        ∑ j, (A : Matrix ι ι ℝ) i j • pushVector e (f.1 j) := by
      refine (Fintype.sum_of_injective e e.injective _ _ (fun b hb => ?_) fun j => ?_).symm
      · rw [h.2 _ _ (Or.inr hb), if_neg fun he => hb ⟨i, he⟩, zero_smul]
      · rw [h.1]
        simp [e.injective.extend_apply]
    rw [e.injective.extend_apply, hs]
    ext (b | b)
    · by_cases hb : ∃ j, e j = b
      · obtain ⟨j, rfl⟩ := hb
        simp [pushVector, e.injective.extend_apply, Frame.smul_coe]
      · simp [pushVector, Function.extend_apply' _ _ _ hb]
    · simp [pushVector, Frame.smul_coe]
  · simp only [h.2 a _ (Or.inl fun ⟨i, hi⟩ => ha ⟨i, hi⟩), ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [Function.extend_apply' _ _ _ ha]

/-- A map of data of Madsen–Tillmann spectra, as `H_n → H_{n+1}` is one: a homomorphism of the
groups over the inclusion `A ↦ A ⊕ 1` of the orthogonal groups along an inclusion of coordinates,
which carries the subgroup `N` into the subgroup `N`. The induced map of spectra commutes with the
action of every element.

-/
structure ThomDatum.Map (D : ThomDatum ι) (D' : ThomDatum ι') where
  /-- The inclusion of the coordinates. -/
  coord : ι ↪ ι'
  /-- The homomorphism. -/
  hom : D.K →* D'.K
  continuous_hom : Continuous hom
  mem_N : ∀ n ∈ D.N, hom n ∈ D'.N
  extendsMatrix : ∀ g, ExtendsMatrix coord (D.ρ g).1 (D'.ρ (hom g)).1

namespace ThomDatum.Map

variable {D : ThomDatum ι} {D' : ThomDatum ι'} (F : D.Map D') {q : ℕ}

/-- The image of a point. -/
def point (p : D.Point q) : D'.Point q :=
  ⟨(UniversalSpace.map F.hom p.1.1, Frame.complete F.coord p.1.2.1,
    OnePoint.map (pushVector F.coord) p.1.2.2), fun w hw a => by
    induction hv : p.1.2.2 using OnePoint.rec with
    | infty => simp [hv] at hw
    | coe v =>
      simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
      subst hw
      by_cases ha : ∃ i, F.coord i = a
      · obtain ⟨i, rfl⟩ := ha
        simp only [Frame.complete, F.coord.injective.extend_apply, sum_pushVector_mul]
        exact p.2 v hv i
      · simp [Frame.complete, pushVector, Function.extend_apply' _ _ _ ha,
          Fintype.sum_sum_type]⟩

theorem point_smul (g : D.K) (p : D.Point q) :
    F.point (g • p) = F.hom g • F.point p :=
  Subtype.ext (Prod.ext (UniversalSpace.map_smul F.hom g p.1.1)
    (Prod.ext (Frame.complete_smul (F.extendsMatrix g) p.1.2.1) rfl))

theorem continuous_point : Continuous (F.point (q := q)) :=
  Continuous.subtype_mk
    (((UniversalSpace.continuous_map F.continuous_hom).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
      (((Frame.continuous_complete _).comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        ((continuous_pushPoint _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

/-- The image of a class. -/
def pointClass : D.ThomSpace q → D'.ThomSpace q :=
  Quotient.map F.point fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨by simp [point, ha], by simp [point, hb]⟩
    · exact Or.inr ⟨F.hom n, F.mem_N n hn, (F.point_smul n a).symm⟩

theorem point_suspendPoint (t : I) (p : D.Point q) :
    F.point (D.suspendPoint (t, p)) = D'.suspendPoint (t, F.point p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext (funext fun a => ?_)) ?_))
  · change (Frame.complete F.coord p.1.2.1.raise).1 a =
      ((Frame.complete F.coord p.1.2.1).raise).1 a
    by_cases ha : ∃ i, F.coord i = a
    · obtain ⟨i, rfl⟩ := ha
      ext (b | b)
      · by_cases hb : ∃ j, F.coord j = b
        · obtain ⟨j, rfl⟩ := hb
          simp [Frame.complete, Frame.raise, pushVector, F.coord.injective.extend_apply]
        · simp [Frame.complete, Frame.raise, pushVector, F.coord.injective.extend_apply,
            Function.extend_apply' _ _ _ hb]
      · induction b using Fin.cases <;>
          simp [Frame.complete, Frame.raise, pushVector, F.coord.injective.extend_apply]
    · ext (b | b)
      · simp [Frame.complete, Frame.raise, Function.extend_apply' _ _ _ ha]
      · induction b using Fin.cases <;>
          simp [Frame.complete, Frame.raise, Function.extend_apply' _ _ _ ha]
  · change OnePoint.map (pushVector F.coord) (suspendVector q (t, p.1.2.2)) =
      suspendVector q (t, OnePoint.map (pushVector F.coord) p.1.2.2)
    unfold suspendVector collapseMap
    by_cases h : ∃ y, suspensionChart q y = (t, p.1.2.2)
    · obtain ⟨y, hy⟩ := h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
      simp only [suspensionChart] at h2
      have hy' : suspensionChart q (pushVector F.coord y) =
          (t, OnePoint.map (pushVector F.coord) p.1.2.2) := by
        refine Prod.ext h1 ?_
        simp only [suspensionChart, ← h2, OnePoint.map_some, OnePoint.coe_eq_coe]
        funext k
        rcases k with a | a
        · by_cases ha : ∃ i, F.coord i = a
          · obtain ⟨i, rfl⟩ := ha
            simp [splitFirst, pushVector, F.coord.injective.extend_apply]
          · simp [splitFirst, pushVector, Function.extend_apply' _ _ _ ha]
        · simp [splitFirst, pushVector]
      rw [← hy', ← hy, (isOpenEmbedding_suspensionChart q).injective.extend_apply,
        (isOpenEmbedding_suspensionChart q).injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      symm
      refine (Function.extend_apply' _ _ _ ?_).trans rfl
      rintro ⟨y, hy⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
      induction hv : p.1.2.2 using OnePoint.rec with
      | infty => simp [suspensionChart, hv] at h2
      | coe v =>
        refine h ⟨(splitFirst q).symm ((splitFirst q y).1, v), ?_⟩
        simp only [suspensionChart, Homeomorph.apply_symm_apply, hv]
        exact Prod.ext h1 rfl

/-- The map of Madsen–Tillmann spectra induced by a homomorphism over an inclusion of coordinates.

-/
def spectrumMap : D.madsenTillmann ⟶ D'.madsenTillmann where
  app _ := ⟨F.pointClass, (continuous_point F).quotient_map' _⟩
  map_base q := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (F.point_suspendPoint t a)

theorem smulHom_comp_spectrumMap [D.N.Normal] [D'.N.Normal] (g : D.K) :
    D.smulHom g ≫ F.spectrumMap = F.spectrumMap ≫ D'.smulHom (F.hom g) := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (F.point_smul g a)

theorem spectrumMap_id (F : D.Map D) (hc : ∀ i, F.coord i = i) (hh : ∀ g, F.hom g = g) :
    F.spectrumMap = 𝟙 _ := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ p =>
    refine congrArg (Quotient.mk _) ?_
    have e1 : (F.coord : ι → ι) = id := funext hc
    have e2 : (F.hom : D.K → D.K) = id := funext hh
    have hv : (pushVector F.coord : Ambient ι q → Ambient ι q) = id := by
      funext w k
      rcases k with a | a
      · simp only [pushVector, Sum.elim_inl, e1, id_eq]
        exact Function.injective_id.extend_apply _ _ a
      · rfl
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (Subtype.ext (funext fun a => ?_)) ?_))
    · refine Subtype.ext (funext fun i => ?_)
      change Cone.map F.hom (p.1.1.1 i) = p.1.1.1 i
      rw [e2]
      induction p.1.1.1 i using Quotient.inductionOn with | _ a => rfl
    · change (Frame.complete F.coord p.1.2.1).1 a = p.1.2.1.1 a
      simp only [Frame.complete, hv, e1]
      exact Function.injective_id.extend_apply _ _ a
    · change OnePoint.map (pushVector F.coord) p.1.2.2 = p.1.2.2
      rw [hv]
      exact congrFun Option.map_id p.1.2.2

variable {ι'' : Type} [Fintype ι''] [DecidableEq ι''] {D'' : ThomDatum ι''}

theorem spectrumMap_comp (G : D'.Map D'') (H : D.Map D'')
    (hc : ∀ i, H.coord i = G.coord (F.coord i)) (hh : ∀ g, H.hom g = G.hom (F.hom g)) :
    F.spectrumMap ≫ G.spectrumMap = H.spectrumMap := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ p =>
    refine congrArg (Quotient.mk _) ?_
    have hv : ∀ w : Ambient ι q,
        pushVector G.coord (pushVector F.coord w) = pushVector H.coord w := fun w => by
      funext k
      rcases k with c | c
      · by_cases hG : ∃ b, G.coord b = c
        · obtain ⟨b, rfl⟩ := hG
          by_cases hF : ∃ i, F.coord i = b
          · obtain ⟨i, rfl⟩ := hF
            simp only [← hc, pushVector, Sum.elim_inl]
            rw [H.coord.injective.extend_apply, hc, G.coord.injective.extend_apply]
            simp [F.coord.injective.extend_apply]
          · have hH : ¬∃ i, H.coord i = G.coord b := fun ⟨i, hi⟩ =>
              hF ⟨i, G.coord.injective ((hc i).symm.trans hi)⟩
            simp [pushVector, G.coord.injective.extend_apply, Function.extend_apply' _ _ _ hF,
              Function.extend_apply' _ _ _ hH]
        · have hH : ¬∃ i, H.coord i = c := fun ⟨i, hi⟩ => hG ⟨F.coord i, (hc i).symm.trans hi⟩
          simp [pushVector, Function.extend_apply' _ _ _ hG, Function.extend_apply' _ _ _ hH]
      · rfl
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (Subtype.ext (funext fun c => ?_)) ?_))
    · refine (UniversalSpace.map_map F.hom G.hom p.1.1).trans ?_
      rw [show G.hom ∘ F.hom = H.hom from funext fun g => (hh g).symm]
      rfl
    · change (Frame.complete G.coord (Frame.complete F.coord p.1.2.1)).1 c =
        (Frame.complete H.coord p.1.2.1).1 c
      simp only [Frame.complete]
      by_cases hG : ∃ b, G.coord b = c
      · obtain ⟨b, rfl⟩ := hG
        rw [G.coord.injective.extend_apply]
        by_cases hF : ∃ i, F.coord i = b
        · obtain ⟨i, rfl⟩ := hF
          rw [F.coord.injective.extend_apply, ← hc, H.coord.injective.extend_apply, hv]
        · have hH : ¬∃ i, H.coord i = G.coord b := fun ⟨i, hi⟩ =>
            hF ⟨i, G.coord.injective ((hc i).symm.trans hi)⟩
          rw [Function.extend_apply' _ _ _ hF, Function.extend_apply' _ _ _ hH]
          funext k
          rcases k with d | d
          · by_cases hd : ∃ b', G.coord b' = d
            · obtain ⟨b', rfl⟩ := hd
              simp [pushVector, G.coord.injective.extend_apply, G.coord.injective.eq_iff]
            · simp [pushVector, Function.extend_apply' _ _ _ hd,
                show G.coord b ≠ d from fun e => hd ⟨b, e⟩]
          · rfl
      · have hH : ¬∃ i, H.coord i = c := fun ⟨i, hi⟩ => hG ⟨F.coord i, (hc i).symm.trans hi⟩
        rw [Function.extend_apply' _ _ _ hG, Function.extend_apply' _ _ _ hH]
    · change OnePoint.map (pushVector G.coord) (OnePoint.map (pushVector F.coord) p.1.2.2) =
        OnePoint.map (pushVector H.coord) p.1.2.2
      cases p.1.2.2 using OnePoint.rec with
      | infty => rfl
      | coe w => exact congrArg ((↑) : Ambient ι'' q → OnePoint (Ambient ι'' q)) (hv w)

end ThomDatum.Map

end StableHomotopy

end Canon

end
