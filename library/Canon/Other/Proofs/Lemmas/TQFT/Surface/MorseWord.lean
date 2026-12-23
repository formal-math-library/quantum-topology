import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutMorphism
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelProduct
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceOperator
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten

/-!
# The operator of a Morse function as a composite of slab operators

The regular values between the critical values of an adapted Morse function cut the bordism into
slabs which are elementary bordisms. So the function has an operator, and this operator is the
image of the bordism under any functorial assignment which agrees with the piece operators on
elementary bordisms.

## Main results

* `exists_isMorseSubdivision`: subdivisions exist;
* `exists_isMorseOperator`: the operator exists, given the operators of elementary bordisms;
* `IsMorseOperator.eq_of_functorial`: it is the image of the bordism.
-/

open Set Filter Function Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

universe u v

/-- An adapted Morse function has a subdivision. -/
theorem exists_isMorseSubdivision {X Y : ClosedOrientedManifold 1} {W : Bordism X Y}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), IsMorseSubdivision (collarModel 1) f t := by
  classical
  set v : Finset ℝ := hf.finite_criticalPoints.toFinset.image f
  set n := v.card
  have hv : ∀ {s}, s ∈ v ↔ ∃ z, IsCriticalPoint (collarModel 1) f z ∧ f z = s := by simp [v]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have he : ∀ z, ¬IsCriticalPoint (collarModel 1) f z := fun z hz ↦ by
      have : f z ∈ v := hv.2 ⟨z, hz, rfl⟩
      rw [Finset.card_eq_zero.1 hn] at this
      simp at this
    refine ⟨1, ![0, 1], ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; norm_num, rfl, rfl,
      fun i x hx ↦ absurd hx (he x), fun x hx ↦ absurd hx (he x), .inl ⟨rfl, he⟩⟩⟩
  set o : Fin n ↪o ℝ := v.orderEmbOfFin rfl
  have ho : ∀ i, o i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨z, hz, he⟩ := hv.1 (v.orderEmbOfFin_mem rfl i)
    exact he ▸ hf.criticalValue_mem_Ioo hz
  let t : Fin (n + 1) → ℝ := fun i ↦
    if h0 : (i : ℕ) = 0 then 0 else if h1 : (i : ℕ) = n then 1
      else (o ⟨i - 1, by omega⟩ + o ⟨i, by omega⟩) / 2
  have hlo : ∀ i : Fin n, t i.castSucc < o i := fun i ↦ by
    simp only [t, Fin.val_castSucc]
    split_ifs with h0 h1
    · exact (ho i).1
    · omega
    · linarith [o.strictMono (show (⟨i - 1, by omega⟩ : Fin n) < i by
        simp only [Fin.lt_def]; omega)]
  have hhi : ∀ i : Fin n, o i < t i.succ := fun i ↦ by
    simp only [t, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    split_ifs with h1
    · exact (ho i).2
    have := i.isLt
    linarith [o.strictMono (show i < (⟨i + 1, by omega⟩ : Fin n) by
        simp only [Fin.lt_def]; omega),
        show o ⟨i + 1 - 1, by omega⟩ = o i from congrArg o (Fin.ext (by simp))]
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i ↦ (hlo i).trans (hhi i)
  have hsep : ∀ (i : Fin (n + 1)) (j : Fin n), t i ≠ o j := fun i j h ↦ by
    rcases lt_or_ge (j : ℕ) i with hj | hj
    · exact ((hhi j).trans_le (hmono.monotone (show j.succ ≤ i from hj))).ne h.symm
    · exact ((hmono.monotone (show i ≤ j.castSucc from hj)).trans_lt (hlo j)).ne h
  have hmem : ∀ z, IsCriticalPoint (collarModel 1) f z → ∃ j, o j = f z := fun z hz ↦ by
    have : f z ∈ range o := by rw [Finset.range_orderEmbOfFin]; exact hv.2 ⟨z, hz, rfl⟩
    exact this
  refine ⟨n, t, ⟨hmono, by simp [t], by simp [t, hn.ne'], fun i z hz ↦ ?_, fun z _ ↦ hf.mem_Icc z,
    .inr fun i ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := hmem z hz
    exact hj ▸ (hsep i j).symm
  · obtain ⟨z, hz, hzi⟩ := hv.1 (v.orderEmbOfFin_mem rfl i)
    refine ⟨z, ⟨hz, hzi.symm ▸ ⟨hlo i, hhi i⟩⟩, fun y hy ↦ hf.injOn_criticalPoints hy.1 hz ?_⟩
    obtain ⟨j, hj⟩ := hmem y hy.1
    rw [hzi, ← hj]
    rcases lt_trichotomy j i with h | h | h
    · exact absurd (hj ▸ hy.2.1 : t i.castSucc < o j)
        ((hhi j).le.trans (hmono.monotone (show j.succ ≤ i.castSucc from h))).not_gt
    · exact congrArg o h
    · exact absurd (hj ▸ hy.2.2 : o j < t i.succ)
        ((hmono.monotone (show i.succ ≤ j.castSucc from h)).trans (hlo j).le).not_gt

section PieceOperators

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k) {M N S M' N' S' : Type v}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace M']
  [TopologicalSpace N'] [TopologicalSpace S'] [Finite (ConnectedComponents M)]
  [Finite (ConnectedComponents N)] [Finite (ConnectedComponents M')]
  [Finite (ConnectedComponents N')] {i : M → S} {j : N → S} {hi : Continuous i}
  {hj : Continuous j} {i' : M' → S'} {j' : N' → S'} {hi' : Continuous i'} {hj' : Continuous j'}
  (dM : M ≃ₜ M') (dN : N ≃ₜ N') (dS : S ≃ₜ S')
  (hM : ∀ x, dS (i x) = i' (dM x)) (hN : ∀ y, dS (j y) = j' (dN y))
  {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}

include hM hN

/-- A piece operator is carried along homeomorphisms of the ends and of the slab. -/
theorem IsPieceOperator.exists_of_homeomorph (h : IsPieceOperator C hi hj U) :
    ∃ U', IsPieceOperator C hi' hj' U' := by
  obtain ⟨r, h | h | h | h | h⟩ := h <;>
    obtain ⟨U', hU'⟩ := ActsByPiece.exists_of_homeomorph C (hi' := hi') (hj' := hj') dM dN dS hM hN
        h <;>
    refine ⟨U', r, ?_⟩
  · exact .inl hU'
  · exact .inr (.inl hU')
  · exact .inr (.inr (.inl hU'))
  · exact .inr (.inr (.inr (.inl hU')))
  · exact .inr (.inr (.inr (.inr hU')))

/-- Piece operators of homeomorphic slabs agree through the homeomorphisms of the ends. -/
theorem IsPieceOperator.mapHomeomorph_apply (h : IsPieceOperator C hi hj U)
    {U' : labelledTensor k C.obj.X M' →ₗ[k] labelledTensor k C.obj.X N'}
    (h' : IsPieceOperator C hi' hj' U') (a : labelledTensor k C.obj.X M) :
    labelledTensor.mapHomeomorph dN (U a) = U' (labelledTensor.mapHomeomorph dM a) := by
  rw [← labelledTensor.mapComponents_componentsEquiv,
    ← labelledTensor.mapComponents_componentsEquiv]
  exact IsPieceOperator.transport C (Labelling.componentsEquiv dM) (Labelling.componentsEquiv dN)
    (Labelling.componentsEquiv dS)
    (fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Labelling.componentsEquiv, Continuous.connectedComponentsMap_mk, hM])
    (fun c ↦ by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Labelling.componentsEquiv, Continuous.connectedComponentsMap_mk, hN]) h h' a

end PieceOperators

variable {k : Type u} [CommRing k] {C : CommFrobeniusAlgebra k}

section Slab

variable {X Y A B : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {a b : ℝ}
  {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b} {S₀ S₁ S : Set W.carrier}

/-- A slab, with its two ends, is the set of points between the levels, with the two levels. -/
theorem IsSlab.exists_homeomorphs (hP : IsSlab P l₀ l₁) (hf : Continuous f)
    (h₀ : S₀ = f ⁻¹' {a}) (h₁ : S₁ = f ⁻¹' {b}) (h : S = f ⁻¹' Icc a b) :
    ∃ (e₀ : A.carrier ≃ₜ S₀) (e₁ : B.carrier ≃ₜ S₁) (e : P.toBordism.carrier ≃ₜ S),
      (∀ x, (e₀ x : W.carrier) = l₀.chart (x, a)) ∧ (∀ y, (e₁ y : W.carrier) = l₁.chart (y, b)) ∧
      ∀ (hs₀ : S₀ ⊆ S) (hs₁ : S₁ ⊆ S),
        (∀ x, e (P.toBordism.inCollar (x, 0)) = Set.inclusion hs₀ (e₀ x)) ∧
        ∀ y, e (P.toBordism.outCollar (y, 0)) = Set.inclusion hs₁ (e₁ y) := by
  obtain ⟨d₀, hd₀⟩ := l₀.exists_levelHomeomorph hf
  obtain ⟨d₁, hd₁⟩ := l₁.exists_levelHomeomorph hf
  exact ⟨d₀.trans (Homeomorph.setCongr h₀.symm), d₁.trans (Homeomorph.setCongr h₁.symm),
    hP.homeomorph.trans (Homeomorph.setCongr h.symm), hd₀, hd₁, fun hs₀ hs₁ ↦
      ⟨fun x ↦ Subtype.ext ((hP.inMap_zero x).trans (hd₀ x).symm),
        fun y ↦ Subtype.ext ((hP.outMap_zero y).trans (hd₁ y).symm)⟩⟩

/-- The two levels of a slab lie in the closure of the open slab. -/
theorem IsSlab.levels_subset_closure (hP : IsSlab P l₀ l₁) :
    f ⁻¹' {a} ∪ f ⁻¹' {b} ⊆ closure (f ⁻¹' Ioo a b) := by
  have hd := Canon.MorseExample.dense_interior (collarModel 1) (M := P.toBordism.carrier)
  have key : P.carrier ⊆ closure (f ⁻¹' Ioo a b) := by
    rw [← P.range_val]
    rintro _ ⟨q, rfl⟩
    refine map_mem_closure P.continuous_val (hd q) fun w hw ↦ hP.mem_inner_iff.1 ?_
    by_contra hn
    refine ((collarModel 1).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw ?_
    show w ∈ (collarModel 1).boundary P.toBordism.carrier
    rw [P.toBordism.boundary_eq]
    obtain ⟨(v | ⟨x, s⟩) | ⟨y, s⟩, rfl⟩ := P.surjective_cover w
    · exact absurd v.2 hn
    · obtain rfl : s = 0 := P.inMap_notMem_inner_iff.1 hn
      exact .inl ⟨(x, 0), rfl, rfl⟩
    · obtain rfl : s = 0 := P.outMap_notMem_inner_iff.1 hn
      exact .inr ⟨(y, 0), rfl, rfl⟩
  refine union_subset ?_ ?_ <;> refine Subset.trans ?_ key
  · rw [hP.level_left]
    exact image_subset_iff.2 fun p _ ↦ P.inMap_mem p
  · rw [hP.level_right]
    exact image_subset_iff.2 fun p _ ↦ P.outMap_mem p

end Slab

variable (C) in
/-- Every bordism with a standard Morse function with at most one critical point has a piece
operator, and a critical point changes the number of circles. -/
def HasElementaryOperators : Prop :=
  ∀ {A B : ClosedOrientedManifold 1} (W : Bordism A B) (g : W.carrier → ℝ),
    IsStandardMorse W g → {z | IsCriticalPoint (collarModel 1) g z}.Subsingleton →
      (∃ U, IsPieceOperator C (continuous_inEnd W) (continuous_outEnd W) U) ∧
        ({z | IsCriticalPoint (collarModel 1) g z}.Nonempty →
          componentCount A.carrier ≠ componentCount B.carrier)

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}

/-- Every regular value in the unit interval is a cut level. -/
theorem exists_cutLevel (hf : IsStandardMorse W f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ t) :
    ∃ A, Nonempty (CutLevel W f A t) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact ⟨X, ⟨CutLevel.bottom hf⟩⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact ⟨Y, ⟨CutLevel.top hf⟩⟩
  obtain ⟨n, a, b, ha, hb, ⟨L⟩⟩ := exists_levelProduct hf.adapted ⟨h0, h1⟩ hr
  exact ⟨_, ⟨CutLevel.ofProduct hf.adapted.isMorse.1.continuous
    (L.restrict (le_max_left a 0) (min_le_left b 1)) (le_max_right a 0) (min_le_right b 1)
    ⟨max_lt ha h0, lt_min hb h1⟩⟩⟩

/-- A function with the same critical values and sides of each number of a subdivision has the
same subdivision. -/
theorem _root_.Canon.IsMorseSubdivision.congr {f' : W.carrier → ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : IsMorseSubdivision (collarModel 1) f t)
    (hc : ∀ z, IsCriticalPoint (collarModel 1) f' z ↔ IsCriticalPoint (collarModel 1) f z)
    (he : ∀ z, IsCriticalPoint (collarModel 1) f z → f' z = f z) :
    IsMorseSubdivision (collarModel 1) f' t where
  strictMono := ht.strictMono
  first := ht.first
  last := ht.last
  regular i z hz := by rw [he z ((hc z).1 hz)]; exact ht.regular i z ((hc z).1 hz)
  mem_Icc z hz := by rw [he z ((hc z).1 hz)]; exact ht.mem_Icc z ((hc z).1 hz)
  separates := ht.separates.imp (fun h ↦ ⟨h.1, fun z hz ↦ h.2 z ((hc z).1 hz)⟩) fun h i ↦ by
    obtain ⟨z, ⟨hz, hzi⟩, hu⟩ := h i
    refine ⟨z, ⟨(hc z).2 hz, by rw [he z hz]; exact hzi⟩, fun y hy ↦ ?_⟩
    exact hu y ⟨(hc y).1 hy.1, by rw [← he y ((hc y).1 hy.1)]; exact hy.2⟩

/-- An adapted Morse function has an operator. -/
theorem exists_isMorseOperator (hel : HasElementaryOperators C)
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) :
    ∃ U, IsMorseOperator C W f U := by
  obtain ⟨m, t, ht⟩ := exists_isMorseSubdivision hf
  obtain ⟨f', hf', hm, -⟩ := W.exists_isStandardMorse_isModification hf isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) (finite_range t)
    fun z hz ↦ fun ⟨i, hi⟩ ↦ ht.regular i z hz hi.symm
  have ht' := ht.congr hm.isCriticalPoint_iff fun _ hz ↦ hm.apply_eq hz
  have hlevel : ∀ i, f ⁻¹' {t i} = f' ⁻¹' {t i} := fun i ↦
    ext fun z ↦ ((hm.compare _ (mem_range_self i) z).2).symm
  have hge : ∀ i z, t i ≤ f z ↔ t i ≤ f' z := fun i z ↦ by
    rw [← not_lt, ← not_lt, (hm.compare _ (mem_range_self i) z).1]
  have hle : ∀ i z, f z ≤ t i ↔ f' z ≤ t i := fun i z ↦ by
    obtain ⟨h, h'⟩ := hm.compare _ (mem_range_self i) z
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h, h']
  have hmemI : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨ht.first ▸ ht.strictMono.monotone (Fin.zero_le i),
      ht.last ▸ ht.strictMono.monotone (Fin.le_last i)⟩
  choose A hA using fun i ↦ exists_cutLevel hf' (hmemI i) (ht'.regular i)
  have hfin : ∀ i, Finite (ConnectedComponents (f ⁻¹' {t i})) := fun i ↦ by
    obtain ⟨l⟩ := hA i
    obtain ⟨d, -⟩ := l.exists_levelHomeomorph hf'.adapted.isMorse.1.continuous
    exact .of_equiv _ (Labelling.componentsEquiv (d.trans (Homeomorph.setCongr (hlevel i).symm)))
  have hV : ∀ i : Fin m, ∃ V, IsElementaryOperator C f (t i.castSucc) (t i.succ) V := fun i ↦ by
    obtain ⟨l₀⟩ := hA i.castSucc
    obtain ⟨l₁⟩ := hA i.succ
    have hab := ht.strictMono i.castSucc_lt_succ
    obtain ⟨P, hP⟩ := exists_isSlab hf'.adapted l₀ l₁ hab
    obtain ⟨g, hg, hgc⟩ := hP.exists_isStandardMorse hf' hab fun z hz ↦
      ⟨ht'.regular _ z hz, ht'.regular _ z hz⟩
    have hs : {z | IsCriticalPoint (collarModel 1) f' z ∧
        f' z ∈ Ioo (t i.castSucc) (t i.succ)}.Subsingleton := fun y hy z hz ↦ by
      rcases ht'.separates with h | h
      exacts [absurd hy.1 (h.2 y), (h i).unique hy hz]
    obtain ⟨⟨U, hU⟩, hne⟩ := hel P.toBordism g hg fun y hy z hz ↦ P.val_injective
      (hs (hgc.le (mem_image_of_mem _ hy)) (hgc.le (mem_image_of_mem _ hz)))
    have hS : f ⁻¹' Icc (t i.castSucc) (t i.succ) = f' ⁻¹' Icc (t i.castSucc) (t i.succ) :=
      ext fun z ↦ and_congr (hge _ z) (hle _ z)
    have hIoo : f ⁻¹' Ioo (t i.castSucc) (t i.succ) = f' ⁻¹' Ioo (t i.castSucc) (t i.succ) :=
      ext fun z ↦ and_congr (lt_iff_lt_of_le_iff_le (hle _ z))
        (hm.compare _ (mem_range_self _) z).1.symm
    obtain ⟨e₀, e₁, e, -, -, he⟩ :=
      hP.exists_homeomorphs hf'.adapted.isMorse.1.continuous (hlevel _) (hlevel _) hS
    obtain ⟨hi, ho⟩ := he (preimage_singleton_subset_Icc_left f hab.le)
      (preimage_singleton_subset_Icc_right f hab.le)
    obtain ⟨V, hV⟩ := IsPieceOperator.exists_of_homeomorph C
      (hi' := continuous_inclusion (preimage_singleton_subset_Icc_left f hab.le))
      (hj' := continuous_inclusion (preimage_singleton_subset_Icc_right f hab.le)) e₀ e₁ e hi ho hU
    have hcrit : {z | IsCriticalPoint (collarModel 1) f z ∧ f z ∈ Ioo (t i.castSucc) (t i.succ)} =
        {z | IsCriticalPoint (collarModel 1) f' z ∧ f' z ∈ Ioo (t i.castSucc) (t i.succ)} :=
      ext fun z ↦ and_congr (hm.isCriticalPoint_iff z).symm (Set.ext_iff.1 hIoo z)
    refine ⟨V, hf.isMorse, fun z hz ↦ ⟨ht.regular _ z hz, ht.regular _ z hz⟩,
      ⟨hcrit ▸ hs, fun h ↦ ?_⟩,
      Canon.MorseExample.boundary_values_of_zero_one (Canon.MorseExample.boundary_values_bordism hf)
        (fun h ↦ h.1.not_ge (hmemI _).1) (fun h ↦ h.2.not_ge (hmemI _).2),
      ?_, hab, hV⟩
    · rw [← Labelling.componentCount_eq e₀, ← Labelling.componentCount_eq e₁]
      rw [hcrit, ← hgc] at h
      exact hne h.of_image
    · rw [hlevel, hlevel, hIoo]
      exact hP.levels_subset_closure
  choose V hV using hV
  obtain ⟨e₀, he₀⟩ := (CutLevel.bottom hf').exists_levelHomeomorph hf'.adapted.isMorse.1.continuous
  obtain ⟨e₁, he₁⟩ := (CutLevel.top hf').exists_levelHomeomorph hf'.adapted.isMorse.1.continuous
  let d₀ : X.carrier ≃ₜ f ⁻¹' {t 0} :=
    e₀.trans (Homeomorph.setCongr (by rw [hlevel, ht.first]))
  let d₁ : Y.carrier ≃ₜ f ⁻¹' {t (Fin.last m)} :=
    e₁.trans (Homeomorph.setCongr (by rw [hlevel, ht.last]))
  let P : ∀ i, labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X (f ⁻¹' {t i}) :=
    Fin.induction (labelledTensor.mapHomeomorph d₀) fun i p ↦ V i ∘ₗ p
  refine ⟨labelledTensor.mapHomeomorph d₁.symm ∘ₗ P (Fin.last m), hf, m, t, ht, hfin, d₀, d₁, P,
    fun x ↦ ?_, fun y ↦ ?_, rfl, fun i ↦ ⟨V i, hV i, Fin.induction_succ _ _ i⟩, ?_⟩
  · refine (he₀ x).trans ?_
    show W.inCollar (x, Manifold.halfLineMk 0) = _; rw [Manifold.halfLineMk_of_nonpos le_rfl]
  · refine (he₁ y).trans ?_
    show W.outCollar (y, Manifold.halfLineMk (1 - 1)) = _; rw
        [sub_self, Manifold.halfLineMk_of_nonpos le_rfl]
  · exact LinearMap.ext fun x ↦ (labelledTensor.mapHomeomorph_mapHomeomorph_symm d₁ _).symm

/-- The operator of a Morse function is the image of its bordism under any functorial assignment
of maps of labelled tensors that gives the piece operators on elementary bordisms. -/
theorem IsMorseOperator.eq_of_functorial
    (op : ∀ {A B : Bord 1}, (A ⟶ B) → (labelledTensor k C.obj.X A.manifold.carrier →ₗ[k]
      labelledTensor k C.obj.X B.manifold.carrier))
    (hcomp : ∀ {A B D : Bord 1} (φ : A ⟶ B) (ψ : B ⟶ D), op (φ ≫ ψ) = op ψ ∘ₗ op φ)
    (hel : ∀ {A B : Bord 1} (V : Bordism A.manifold B.manifold) (g : V.carrier → ℝ),
      IsStandardMorse V g → {z | IsCriticalPoint (collarModel 1) g z}.Subsingleton →
        ∀ U, IsPieceOperator C (continuous_inEnd V) (continuous_outEnd V) U →
          op (Bord.homMk V) = U)
    (hex : HasElementaryOperators C)
    {U : labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X Y.carrier}
    (h : IsMorseOperator C W f U) :
    U = op (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W) := by
  obtain ⟨hf, m, t, ht, hfin, d₀, d₁, T, hd₀, hd₁, hT0, hT, hU⟩ := h
  obtain ⟨f', hf', hm, -⟩ := W.exists_isStandardMorse_isModification hf isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) (finite_range t)
    fun z hz ↦ fun ⟨i, hi⟩ ↦ ht.regular i z hz hi.symm
  have ht' := ht.congr hm.isCriticalPoint_iff fun _ hz ↦ hm.apply_eq hz
  have hlevel : ∀ i, f ⁻¹' {t i} = f' ⁻¹' {t i} := fun i ↦
    ext fun z ↦ ((hm.compare _ (mem_range_self i) z).2).symm
  have hS : ∀ i : Fin m, f ⁻¹' Icc (t i.castSucc) (t i.succ) =
      f' ⁻¹' Icc (t i.castSucc) (t i.succ) := fun i ↦ ext fun z ↦ by
    obtain ⟨ha, -⟩ := hm.compare _ (mem_range_self i.castSucc) z
    obtain ⟨hb, hb'⟩ := hm.compare _ (mem_range_self i.succ) z
    show t i.castSucc ≤ f z ∧ f z ≤ t i.succ ↔ t i.castSucc ≤ f' z ∧ f' z ≤ t i.succ
    rw [← not_lt, ← ha, not_lt, le_iff_lt_or_eq (a := f z), ← hb, ← hb', ← le_iff_lt_or_eq]
  have hcont := hf'.adapted.isMorse.1.continuous
  -- one slab
  have step : ∀ (i : Fin m) {A B : ClosedOrientedManifold 1} {a b : ℝ}, a = t i.castSucc →
      b = t i.succ → ∀ (l₀ : CutLevel W f' A a) (l₁ : CutLevel W f' B b) (P : W.Piece A B),
      IsSlab P l₀ l₁ →
      ∀ (d : A.carrier ≃ₜ f ⁻¹' {t i.castSucc}) (d' : B.carrier ≃ₜ f ⁻¹' {t i.succ}),
      (∀ x, (d x : W.carrier) = l₀.chart (x, a)) → (∀ y, (d' y : W.carrier) = l₁.chart (y, b)) →
      ∀ V, IsElementaryOperator C f (t i.castSucc) (t i.succ) V →
        ∀ x, labelledTensor.mapHomeomorph d'
          (op (Bord.homMk (X := ⟨A⟩) (Y := ⟨B⟩) P.toBordism) x) =
            V (labelledTensor.mapHomeomorph d x) := by
    intro i A B a b ha hb
    subst ha hb
    intro l₀ l₁ P hP d d' hd hd' V hV x
    obtain ⟨-, -, -, -, -, hab, hV⟩ := hV
    obtain ⟨g, hg, hgc⟩ := hP.exists_isStandardMorse hf' hab fun z hz ↦
      ⟨ht'.regular _ z hz, ht'.regular _ z hz⟩
    have hs : {z | IsCriticalPoint (collarModel 1) g z}.Subsingleton := fun y hy z hz ↦ by
      have hy' := hgc.le (mem_image_of_mem _ hy)
      have hz' := hgc.le (mem_image_of_mem _ hz)
      rcases ht'.separates with h | h
      exacts [absurd hy'.1 (h.2 _), P.val_injective ((h i).unique hy' hz')]
    obtain ⟨⟨U₁, hU₁⟩, -⟩ := hex P.toBordism g hg hs
    rw [hel (A := ⟨A⟩) (B := ⟨B⟩) P.toBordism g hg hs U₁ hU₁]
    obtain ⟨e₀, e₁, e, he₀, he₁, he⟩ :=
      hP.exists_homeomorphs hcont (hlevel _) (hlevel _) (hS i)
    obtain rfl : d = e₀ := Homeomorph.ext fun x ↦ Subtype.ext ((hd x).trans (he₀ x).symm)
    obtain rfl : d' = e₁ := Homeomorph.ext fun y ↦ Subtype.ext ((hd' y).trans (he₁ y).symm)
    obtain ⟨hi, ho⟩ := he (preimage_singleton_subset_Icc_left f hab.le)
      (preimage_singleton_subset_Icc_right f hab.le)
    exact IsPieceOperator.mapHomeomorph_apply C d d' e hi ho hU₁ hV x
  have hmemI : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨ht.first ▸ ht.strictMono.monotone (Fin.zero_le i),
      ht.last ▸ ht.strictMono.monotone (Fin.le_last i)⟩
  have hbottom : ∀ x, (d₀ x : W.carrier) = (CutLevel.bottom hf').chart (x, 0) := fun x ↦
    (hd₀ x).trans (by
      show _ = W.inCollar (x, Manifold.halfLineMk 0)
      rw [Manifold.halfLineMk_of_nonpos le_rfl])
  have key : ∀ i : Fin (m + 1), i ≠ 0 → ∀ {A : ClosedOrientedManifold 1} {b : ℝ}, b = t i →
      ∀ (l : CutLevel W f' A b) (R : W.Piece X A), IsSlab R (CutLevel.bottom hf') l →
      ∀ (d : A.carrier ≃ₜ f ⁻¹' {t i}), (∀ x, (d x : W.carrier) = l.chart (x, b)) →
      ∀ a, T i a = labelledTensor.mapHomeomorph d
        (op (Bord.homMk (X := ⟨X⟩) (Y := ⟨A⟩) R.toBordism) a) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun h ↦ absurd rfl h
    | succ i ih =>
      intro _ B b hb l₁ R hR d' hd' a
      obtain ⟨V, hV, hTV⟩ := hT i
      rw [hTV, LinearMap.comp_apply]
      by_cases h0 : i.castSucc = 0
      · obtain ⟨d, hd, hTd⟩ : ∃ d : X.carrier ≃ₜ f ⁻¹' {t i.castSucc},
            (∀ x, (d x : W.carrier) = (CutLevel.bottom hf').chart (x, 0)) ∧
              T i.castSucc = labelledTensor.mapHomeomorph d := by
          rw [h0]
          exact ⟨d₀, hbottom, hT0⟩
        rw [hTd]
        exact (step i (by rw [h0, ht.first]) hb _ l₁ R hR d d' hd hd' V hV a).symm
      · obtain ⟨A, ⟨l₀⟩⟩ := exists_cutLevel hf' (hmemI _) (ht'.regular i.castSucc)
        obtain ⟨e, he⟩ := l₀.exists_levelHomeomorph hcont
        have hab : t i.castSucc < b := hb ▸ ht.strictMono i.castSucc_lt_succ
        have h0' : 0 < t i.castSucc := ht.first ▸ ht.strictMono (Fin.pos_iff_ne_zero.2 h0)
        obtain ⟨P, hP⟩ := exists_isSlab hf'.adapted l₀ l₁ hab
        obtain ⟨R₀, hR₀⟩ := exists_isSlab hf'.adapted (CutLevel.bottom hf') l₀ h0'
        rw [← hR₀.homMk_comp hP hR h0' hab, hcomp, LinearMap.comp_apply,
          ih h0 rfl l₀ R₀ hR₀ (e.trans (Homeomorph.setCongr (hlevel _).symm)) he a]
        exact (step i rfl hb l₀ l₁ P hP (e.trans (Homeomorph.setCongr (hlevel _).symm)) d' he hd'
          V hV _).symm
  have htop : ∀ y, (CutLevel.top hf').chart (y, 1) = W.outCollar (y, 0) := fun y ↦ by
    show W.outCollar (y, Manifold.halfLineMk (1 - 1)) = _
    rw [sub_self, Manifold.halfLineMk_of_nonpos le_rfl]
  obtain ⟨R, hR⟩ := exists_isSlab hf'.adapted (CutLevel.bottom hf') (CutLevel.top hf') zero_lt_one
  refine LinearMap.ext fun a ↦ labelledTensor.mapHomeomorph_injective d₁ ?_
  rw [← LinearMap.comp_apply (f := labelledTensor.mapHomeomorph d₁), ← hU,
    key _ (fun h ↦ zero_ne_one (ht.first.symm.trans (h ▸ ht.last))) ht.last.symm _ R hR d₁
      (fun y ↦ (hd₁ y).trans (htop y).symm),
    hR.homMk_eq_self]

end Canon.TQFT
