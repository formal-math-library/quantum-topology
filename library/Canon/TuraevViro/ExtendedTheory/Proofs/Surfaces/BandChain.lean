/-
All bands of a banded surface at once, compatibly with replacements.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandReplacement

/-!
# The bands of all circles

For banded surfaces with one and the same successor on their rims the bands are put in one circle
at a time, with one plan for every circle.  This gives for each surface an insertion from the
part closed by discs to the whole surface, and these insertions intertwine the maps of all
replacements under which the parts and the rims agree.

## Main definitions

* `TuraevViro.Surfaces.rimDisc`: the discs on the rims of the part.

## Main results

* `TuraevViro.Surfaces.exists_insertion_step`: the band of one more circle.
* `TuraevViro.Surfaces.exists_insertions`: **the insertions of all bands.**
-/

universe s w v u t

open PreAbstractSimplicialComplex Function TuraevViro.Excision
open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace TuraevViro.Surfaces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {N : ℕ} {J ι : Type}

/-- The disc of the part on the rim `gA` (`true`) or `gR` of a circle. -/
def rimDisc (j : J) (b : Bool) : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool :=
  Sum.inr (⟨j, Set.notMem_empty j⟩, b)

variable {σ : Type t} {n : σ → ℕ} {K : ∀ o, PreAbstractSimplicialComplex (Fin (n o))}
  {P : ∀ o, Set (Fin 3 → Fin (n o))} {K₀ : ∀ o, PreAbstractSimplicialComplex (Fin (n o))}
  {P₀ : ∀ o, Set (Fin 3 → Fin (n o))} {gA gR : ∀ o, Fin N → Fin (n o)} {col : Fin N → J}
  {nxt : Equiv.Perm (Fin N)}
  (h : ∀ o, IsBanded (K o) (P o) (K₀ o) (P₀ o) (gA o) (gR o) col nxt)
  {v : ∀ o, ι → Fin (n o)} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (U : ∀ o, DiscClosure (bandComplex (K o) (K₀ o) (gA o) (gR o) col ∅)
    (bandOrientation (K o) (P o) (K₀ o) (gA o) (gR o) col ∅)
    (bandMarked (v o) (gA o) (gR o) mk ∅))

/-- The insertions of the bands of the circles in `S`, intertwining all replacements. -/
def HasInsertions (S : Set J) {ι₁ : Type}
    {K₁ : ∀ o, PreAbstractSimplicialComplex (Fin (n o))} {P₁ : ∀ o, Set (Fin 3 → Fin (n o))}
    {v₁ : ∀ o, ι₁ → Fin (n o)} (T₁ : ∀ o, DiscClosure (K₁ o) (P₁ o) (v₁ o))
    (j : ι₁ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (q : Q → J) (A B : Q → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool)
    (ins : ∀ o (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C),
      (∀ x, Y (B x) ⊗ Y (A x) ⟶ 𝟙_ (Center C)) →
        ((U o).space k Y →ₗ[k] (T₁ o).space k (Y ∘ j))),
    Injective q ∧ Set.range q = S ∧ (∀ x, A x = rimDisc (q x) true) ∧
      (∀ x, B x = rimDisc (q x) false) ∧
      (∀ o, IsInsertion.{s} k ⟨r.1, r.2.1⟩ (U o) (T₁ o) A B j (ins o)) ∧
      ∀ (o o' : σ) {nS nS' mW mM : ℕ} {ιS : Type} {KS : PreAbstractSimplicialComplex (Fin nS)}
        {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
        {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
        {vS' : ιS → Fin nS'} {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
        {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
        {W : RelativeComplex SS SS' LW QW} {e : Fin nS → Fin (n o)} {e' : Fin nS' → Fin (n o')}
        {q₁ : Fin (n o) → Fin mM} {q₁' : Fin (n o') → Fin mM} {g : Fin mW → Fin mM}
        {M : PreAbstractSimplicialComplex (Fin mM)}
        (_ : IsBandedReplacement KS KS' e e' q₁ q₁' (K o) (P o) (K₀ o) (gA o) (gR o) (K o') (P o')
          (K₀ o') (gA o') (gR o'))
        (hrep : IsReplacement W (T₁ o) (T₁ o') M e e' q₁ q₁' g),
        ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
          (h₀ : IsReplacement W (U o) (U o') M₀ e e' q₁ q₁' g),
          ∀ Y π, hrep.partialMap k (Y ∘ j) r D ∘ₗ ins o Y π =
            ins o' Y π ∘ₗ h₀.partialMap k Y r D

/-- Without bands the identity. -/
theorem hasInsertions_empty :
    HasInsertions.{s} (K := K) (P := P) (K₀ := K₀) (gA := gA) (gR := gR) k r D U ∅ U id :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun _ _ _ => LinearMap.id,
    fun x => x.elim, Set.range_eq_empty _, fun x => x.elim, fun x => x.elim,
    fun o => isInsertion_id k ⟨r.1, r.2.1⟩ (U o) _ _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep => ⟨_, hrep, fun _ _ => rfl⟩⟩

include h hmk in
/-- **The band of one more circle.** -/
theorem exists_insertion_step {S : Set J} {j₀ : J} (hj₀ : j₀ ∉ S)
    {US : ∀ o, DiscClosure (bandComplex (K o) (K₀ o) (gA o) (gR o) col S)
      (bandOrientation (K o) (P o) (K₀ o) (gA o) (gR o) col S)
      (bandMarked (v o) (gA o) (gR o) mk S)}
    {j : ι ⊕ {j : J // j ∉ S} × Bool → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    (hj : ∀ i b, j (Sum.inr (i, b)) = rimDisc i.1 b)
    (hUS : HasInsertions.{s} (K := K) (P := P) (K₀ := K₀) (gA := gA) (gR := gR) k r D U S US j)
    {ι₁ : Type} {K₁ : ∀ o, PreAbstractSimplicialComplex (Fin (n o))}
    {P₁ : ∀ o, Set (Fin 3 → Fin (n o))} {v₁ : ∀ o, ι₁ → Fin (n o)}
    (T₁ : ∀ o, DiscClosure (K₁ o) (P₁ o) (v₁ o))
    (hK₁ : K₁ = fun o => bandComplex (K o) (K₀ o) (gA o) (gR o) col (insert j₀ S))
    (hP₁ : P₁ = fun o => bandOrientation (K o) (P o) (K₀ o) (gA o) (gR o) col (insert j₀ S))
    (jD : ι₁ → ι ⊕ {j : J // j ∉ S} × Bool) (hjD : Injective jD)
    (hv₁ : ∀ o c, v₁ o c = bandMarked (v o) (gA o) (gR o) mk S (jD c))
    (hrange : ∀ x, x ∈ Set.range jD ↔
      x ≠ Sum.inr (⟨j₀, hj₀⟩, true) ∧ x ≠ Sum.inr (⟨j₀, hj₀⟩, false)) :
    HasInsertions.{s} (K := K) (P := P) (K₀ := K₀) (gA := gA) (gR := gR) k r D U (insert j₀ S) T₁
      (j ∘ jD) := by
  classical
  subst hK₁ hP₁
  obtain ⟨Q, _, q, A, B, ins, hq, hqS, hA, hB, hins, hsq⟩ := hUS
  obtain ⟨L, Pl, hL, hnd, hall, hs, hswap⟩ := exists_bandPlan nxt (mk j₀)
  choose emb tri c hemb hc htri hclose using fun o =>
    (h o).exists_isBandClosure hmk hj₀ hL hnd hall hswap (US o) rfl rfl (T₁ o) jD hjD (hv₁ o)
      hrange
  have hnone : ∀ x, q x ≠ j₀ := fun x e => hj₀ (hqS ▸ ⟨x, e⟩)
  refine ⟨Option Q, inferInstance, fun x => x.elim j₀ q,
    fun x => x.elim (j (Sum.inr (⟨j₀, hj₀⟩, true))) A,
    fun x => x.elim (j (Sum.inr (⟨j₀, hj₀⟩, false))) B,
    fun o Y π => (hclose o).isBandGluing.bandMap k hs (Y ∘ j) ⟨r.1, r.2.1⟩ (π none) ∘ₗ
      ins o Y fun x => π (some x), ?_, ?_, ?_, ?_,
    fun o => (hins o).comp_bandMap k ⟨r.1, r.2.1⟩ (hclose o).isBandGluing hs, ?_⟩
  · rintro (_ | x) (_ | y) e
    · rfl
    · exact absurd e.symm (hnone y)
    · exact absurd e (hnone x)
    · exact congrArg some (hq e)
  · ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | y, rfl⟩
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (hqS ▸ ⟨y, rfl⟩)]
    · rintro (rfl | hx)
      · exact ⟨none, rfl⟩
      · obtain ⟨y, rfl⟩ := hqS.symm ▸ hx
        exact ⟨some y, rfl⟩
  · rintro (_ | x)
    exacts [hj _ _, hA x]
  · rintro (_ | x)
    exacts [hj _ _, hB x]
  · intro o o' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hrep
    obtain ⟨hS, hband⟩ := hb.exists_square k (h o) (h o') hmk hj₀ rfl
      (fun y => by rw [hemb o, hemb o']; exact ⟨hb.rim_eq _, hb.rim_eq _⟩)
      (by rw [hc o, hc o']; exact ⟨hb.rim_A _, hb.rim_R _⟩) (hclose o) (hclose o') hrep hs r D
    obtain ⟨M₀, h₀, h₀eq⟩ := hsq o o' hb hS
    refine ⟨M₀, h₀, fun Y π => ?_⟩
    exact (congrArg (· ∘ₗ ins o Y fun x => π (some x)) (hband (Y ∘ j) (π none))).trans
      (congrArg ((hclose o').isBandGluing.bandMap k hs (Y ∘ j) ⟨r.1, r.2.1⟩ (π none) ∘ₗ ·)
        (h₀eq Y fun x => π (some x)))

include h hmk in
/-- **The insertions of all bands.**  From the part closed by discs to the whole surface there is
for every member of the family an insertion along all circles, and these intertwine the maps of
the replacements under which parts and rims agree. -/
theorem exists_insertions [Finite J] [Nonempty J] (T : ∀ o, DiscClosure (K o) (P o) (v o)) :
    ∃ (Q : Type) (_ : Finite Q) (q : Q ≃ J)
      (ins : ∀ o (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C),
        (∀ x, Y (rimDisc (q x) false) ⊗ Y (rimDisc (q x) true) ⟶ 𝟙_ (Center C)) →
          ((U o).space k Y →ₗ[k] (T o).space k (Y ∘ Sum.inl))),
      (∀ o, IsInsertion.{s} k ⟨r.1, r.2.1⟩ (U o) (T o) (fun x => rimDisc (q x) true)
        (fun x => rimDisc (q x) false) Sum.inl (ins o)) ∧
      ∀ (o o' : σ) {nS nS' mW mM : ℕ} {ιS : Type} {KS : PreAbstractSimplicialComplex (Fin nS)}
        {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
        {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
        {vS' : ιS → Fin nS'} {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
        {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
        {W : RelativeComplex SS SS' LW QW} {e : Fin nS → Fin (n o)} {e' : Fin nS' → Fin (n o')}
        {q₁ : Fin (n o) → Fin mM} {q₁' : Fin (n o') → Fin mM} {g : Fin mW → Fin mM}
        {M : PreAbstractSimplicialComplex (Fin mM)}
        (_ : IsBandedReplacement KS KS' e e' q₁ q₁' (K o) (P o) (K₀ o) (gA o) (gR o) (K o') (P o')
          (K₀ o') (gA o') (gR o'))
        (hrep : IsReplacement W (T o) (T o') M e e' q₁ q₁' g),
        ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
          (h₀ : IsReplacement W (U o) (U o') M₀ e e' q₁ q₁' g),
          ∀ Y π, hrep.partialMap k (Y ∘ Sum.inl) r D ∘ₗ ins o Y π =
            ins o' Y π ∘ₗ h₀.partialMap k Y r D := by
  classical
  -- the circles but one
  have key : ∀ S : Finset J,
      ∃ (US : ∀ o, DiscClosure (bandComplex (K o) (K₀ o) (gA o) (gR o) col ↑S)
          (bandOrientation (K o) (P o) (K₀ o) (gA o) (gR o) col ↑S)
          (bandMarked (v o) (gA o) (gR o) mk ↑S))
        (j : ι ⊕ {j : J // j ∉ (S : Set J)} × Bool → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool),
        (∀ c, j (Sum.inl c) = Sum.inl c) ∧ (∀ i b, j (Sum.inr (i, b)) = rimDisc i.1 b) ∧
        HasInsertions.{s} (K := K) (P := P) (K₀ := K₀) (gA := gA) (gR := gR) k r D U ↑S US j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact ⟨U, id, fun _ => rfl, fun _ _ => rfl, hasInsertions_empty k r D U⟩
    | insert j₀ S hj₀ ih =>
      obtain ⟨US, j, hjl, hjr, hUS⟩ := ih
      rw [Finset.coe_insert]
      have hj₀' : j₀ ∉ (S : Set J) := hj₀
      let jD : ι ⊕ {j : J // j ∉ insert j₀ (S : Set J)} × Bool →
          ι ⊕ {j : J // j ∉ (S : Set J)} × Bool :=
        Sum.map id (Prod.map (fun i => ⟨i.1, fun hi => i.2 (Set.mem_insert_of_mem _ hi)⟩) id)
      refine ⟨fun o => ((h o).nonempty_discClosure (T o) mk hmk _).some, j ∘ jD, fun c => hjl c,
        fun i b => hjr _ b, exists_insertion_step h hmk k r D U hj₀' hjr hUS _ rfl rfl jD
          (Sum.map_injective.2 ⟨injective_id, Injective.prodMap
            (fun x y e => Subtype.ext (congrArg Subtype.val e :)) injective_id⟩)
          (fun o c => by rcases c with c | ⟨i, b⟩ <;> rfl) fun x => ?_⟩
      rcases x with c | ⟨⟨i, hi⟩, b⟩
      · exact ⟨fun _ => ⟨Sum.inr_ne_inl.symm, Sum.inr_ne_inl.symm⟩, fun _ => ⟨Sum.inl c, rfl⟩⟩
      · refine ⟨?_, fun hne => ⟨Sum.inr (⟨i, ?_⟩, b), rfl⟩⟩
        · rintro ⟨c | ⟨⟨i', hi'⟩, b'⟩, e⟩
          · exact absurd e Sum.inl_ne_inr
          · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
            obtain rfl : i' = i := congrArg Subtype.val e₁
            constructor <;> intro e₂ <;>
              exact hi' (Set.mem_insert_iff.2 (Or.inl
                (congrArg Subtype.val (Prod.ext_iff.1 (Sum.inr_injective e₂)).1)))
        · rintro (rfl | hi')
          · cases b
            exacts [hne.2 rfl, hne.1 rfl]
          · exact hi hi'
  -- the last circle
  have _ := Fintype.ofFinite J
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨US, j, hjl, hjr, hUS⟩ := key (Finset.univ.erase j₀)
  have hj₀ : j₀ ∉ ((Finset.univ.erase j₀ : Finset J) : Set J) := by simp
  have huniv : insert j₀ ((Finset.univ.erase j₀ : Finset J) : Set J) = Set.univ := by ext; simp
  have hstep := exists_insertion_step h hmk k r D U hj₀ hjr hUS T
    (funext fun o => by rw [huniv, (h o).bandComplex_univ.1])
    (funext fun o => by rw [huniv, (h o).bandComplex_univ.2]) Sum.inl Sum.inl_injective
    (fun _ _ => rfl) (fun x => ?_)
  · have hcomp : j ∘ Sum.inl = Sum.inl := funext hjl
    rw [hcomp, huniv] at hstep
    obtain ⟨Q, hQ, q, A, B, ins, hq, hqS, hA, hB, hins, hsq⟩ := hstep
    obtain rfl : A = fun x => rimDisc (q x) true := funext hA
    obtain rfl : B = fun x => rimDisc (q x) false := funext hB
    exact ⟨Q, hQ, Equiv.ofBijective q ⟨hq, fun x => hqS.symm.subset (Set.mem_univ x)⟩, ins, hins,
      hsq⟩
  · rcases x with c | ⟨⟨i, hi⟩, b⟩
    · exact ⟨fun _ => ⟨Sum.inr_ne_inl.symm, Sum.inr_ne_inl.symm⟩, fun _ => ⟨c, rfl⟩⟩
    · obtain rfl : i = j₀ := by simpa using hi
      refine ⟨fun ⟨c, e⟩ => absurd e Sum.inl_ne_inr, fun hne => ?_⟩
      cases b
      exacts [absurd rfl hne.2, absurd rfl hne.1]

end TuraevViro.Surfaces
