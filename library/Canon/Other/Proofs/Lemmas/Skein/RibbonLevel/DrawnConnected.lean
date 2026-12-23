import Canon.Other.Proofs.Lemmas.Knot.DrawnComponent
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels

/-!
# One colour of a drawn diagram is connected

In a drawing of a diagram every monotone strand of a slice shadows the piece of the realisation
with the same place in the slice, and strands that meet shadow pieces that meet, as the places on
a line are ordered from left to right in both. So if the strands of one colour of a closed graph
form a connected set, then so do the points that a diagram of it draws in that colour.

## Main definitions

* `Canon.Skein.RibbonLevel.Shadow`

## Main results

* `Canon.Skein.RibbonLevel.isConnected_coloured_of_isDrawing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

open SlicedTangle (Slice Generator endPoint orientPiece risingCurve cupCurve capCurve overDepth)
open RibbonTangle (Space restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The points of the pieces of colour `c`. -/
def pieceSet (l : List (κ × (ℝ → Space))) (c : κ) : Set Space :=
  {p | ∃ γ ∈ l, γ.1 = c ∧ p ∈ γ.2 '' Icc 0 1}

lemma pieceSet_append (l l' : List (κ × (ℝ → Space))) :
    pieceSet (l ++ l') = fun c => pieceSet l c ∪ pieceSet l' c := by
  funext c
  ext p
  simp only [pieceSet, List.mem_append, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- Finitely many closed parts make up `R`, each inside the set `Z` of its colour, and shadow
connected sets that make up `K`, colour by colour; parts that meet shadow sets that meet. -/
structure Shadow (Z : κ → Set Space) (R : Set Space) (K : κ → Set Space) where
  /-- The numbers of the parts. -/
  Index : Type
  finite : Finite Index
  /-- The parts. -/
  part : Index → Set Space
  /-- The shadows of the parts. -/
  shade : Index → Set Space
  /-- The colours of the parts. -/
  colour : Index → κ
  isClosed_part : ∀ q, IsClosed (part q)
  nonempty_part : ∀ q, (part q).Nonempty
  isConnected_shade : ∀ q, IsConnected (shade q)
  part_subset : ∀ q, part q ⊆ Z (colour q)
  iUnion_part : ⋃ q, part q = R
  mem_iff : ∀ c p, p ∈ K c ↔ ∃ q, colour q = c ∧ p ∈ shade q
  meet : ∀ q q', (part q ∩ part q').Nonempty → (shade q ∩ shade q').Nonempty

namespace Shadow

variable {Z : κ → Set Space} {R R' : Set Space} {K K' : κ → Set Space}

/-- Nothing shadows nothing. -/
def empty : Shadow Z ∅ fun _ => ∅ where
  Index := Empty
  finite := inferInstance
  part q := q.elim
  shade q := q.elim
  colour q := q.elim
  isClosed_part q := q.elim
  nonempty_part q := q.elim
  isConnected_shade q := q.elim
  part_subset q := q.elim
  iUnion_part := iUnion_of_empty _
  mem_iff := by simp
  meet q := q.elim

lemma part_subset_set (S : Shadow Z R K) (q : S.Index) : S.part q ⊆ R :=
  (subset_iUnion S.part q).trans S.iUnion_part.subset

/-- Two shadowed families together, when parts of the one and the other that meet shadow sets
that meet. -/
def union (S : Shadow Z R K) (S' : Shadow Z R' K')
    (h : ∀ q q', (S.part q ∩ S'.part q').Nonempty → (S.shade q ∩ S'.shade q').Nonempty) :
    Shadow Z (R ∪ R') fun c => K c ∪ K' c where
  Index := S.Index ⊕ S'.Index
  finite := by have := S.finite; have := S'.finite; infer_instance
  part := Sum.elim S.part S'.part
  shade := Sum.elim S.shade S'.shade
  colour := Sum.elim S.colour S'.colour
  isClosed_part q := by cases q; exacts [S.isClosed_part _, S'.isClosed_part _]
  nonempty_part q := by cases q; exacts [S.nonempty_part _, S'.nonempty_part _]
  isConnected_shade q := by cases q; exacts [S.isConnected_shade _, S'.isConnected_shade _]
  part_subset q := by cases q; exacts [S.part_subset _, S'.part_subset _]
  iUnion_part := by rw [iUnion_sum]; exact congrArg₂ _ S.iUnion_part S'.iUnion_part
  mem_iff c p := by simp [S.mem_iff, S'.mem_iff]
  meet q q' := by
    rcases q with q | q <;> rcases q' with q' | q'
    · exact S.meet q q'
    · exact h q q'
    · intro hn
      rw [inter_comm] at hn ⊢
      exact h q' q hn
    · exact S'.meet q q'

/-- On the line at height `z` the shadowed set has `n` points, from left to right `pts`, and the
parts through the point number `j` shadow sets through the end number `off + j` at height `h`. -/
def EndsAt (S : Shadow Z R K) (z : ℝ) (n off : ℕ) (h : ℝ) (pts : ℕ → Space) : Prop :=
  R ∩ {p | p 1 = z} = pts '' Iio n ∧ StrictMonoOn (fun j => pts j 0) (Iio n) ∧
    ∀ j < n, ∀ q, pts j ∈ S.part q → endPoint (off + j) h ∈ S.shade q

/-- The ends of two families side by side. -/
lemma EndsAt.union {S : Shadow Z R K} {S' : Shadow Z R' K'} {z h : ℝ} {n n' off : ℕ}
    {pts pts' : ℕ → Space} (h₁ : S.EndsAt z n off h pts) (h₂ : S'.EndsAt z n' (off + n) h pts')
    (hlt : ∀ p ∈ R, ∀ p' ∈ R', p 1 = z → p' 1 = z → p 0 < p' 0) (hc) :
    (S.union S' hc).EndsAt z (n + n') off h fun j => if j < n then pts j else pts' (j - n) := by
  obtain ⟨e₁, m₁, f₁⟩ := h₁
  obtain ⟨e₂, m₂, f₂⟩ := h₂
  have in₁ : ∀ j < n, pts j ∈ R ∧ pts j 1 = z := fun j hj =>
    e₁.symm.subset (mem_image_of_mem pts hj)
  have in₂ : ∀ j < n', pts' j ∈ R' ∧ pts' j 1 = z := fun j hj =>
    e₂.symm.subset (mem_image_of_mem pts' hj)
  refine ⟨?_, fun i hi j hj hij => ?_, fun j hj q hq => ?_⟩
  · ext p
    constructor
    · rintro ⟨hp | hp, hz⟩
      · obtain ⟨j, hj, rfl⟩ := e₁.subset ⟨hp, hz⟩
        exact ⟨j, show j < n + n' from Nat.lt_add_right n' hj, if_pos hj⟩
      · obtain ⟨j, hj, rfl⟩ := e₂.subset ⟨hp, hz⟩
        refine ⟨n + j, show n + j < n + n' from Nat.add_lt_add_left hj n, ?_⟩
        simp
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < n + n' := hj
      dsimp only
      split_ifs with hjn
      · exact ⟨.inl (in₁ j hjn).1, (in₁ j hjn).2⟩
      · exact ⟨.inr (in₂ _ (by omega)).1, (in₂ _ (by omega)).2⟩
  · have hi' : i < n + n' := hi
    have hj' : j < n + n' := hj
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact m₁ h₁ h₂ hij
    · obtain ⟨ha, ha'⟩ := in₁ i h₁
      obtain ⟨hb, hb'⟩ := in₂ (j - n) (by omega)
      exact hlt _ ha _ hb ha' hb'
    · omega
    · exact m₂ (show i - n < n' by omega) (show j - n < n' by omega) (by omega)
  · dsimp only at hq
    split_ifs at hq with hjn
    · rcases q with q | q
      · exact f₁ j hjn q hq
      · obtain ⟨ha, ha'⟩ := in₁ j hjn
        exact absurd (hlt _ ha _ (S'.part_subset_set q hq) ha' ha') (lt_irrefl _)
    · obtain ⟨hb, hb'⟩ := in₂ (j - n) (by omega)
      rcases q with q | q
      · exact absurd (hlt _ (S.part_subset_set q hq) _ hb hb' hb') (lt_irrefl _)
      · have := f₂ (j - n) (by omega) q hq
        rwa [show off + n + (j - n) = off + j by omega] at this

/-- Two families one on top of the other, meeting on a line where both have the same ends. -/
lemma meet_of_endsAt {S : Shadow Z R K} {S' : Shadow Z R' K'} {z h : ℝ} {n off : ℕ}
    {pts pts' : ℕ → Space} (hR : ∀ p ∈ R, ∀ p' ∈ R', p = p' → p 1 = z)
    (h₁ : S.EndsAt z n off h pts) (h₂ : S'.EndsAt z n off h pts')
    (he : R ∩ {p | p 1 = z} = R' ∩ {p | p 1 = z}) (q : S.Index) (q' : S'.Index)
    (hn : (S.part q ∩ S'.part q').Nonempty) : (S.shade q ∩ S'.shade q').Nonempty := by
  obtain ⟨p, hp, hp'⟩ := hn
  obtain ⟨j, hj, rfl⟩ := h₁.1.subset
    ⟨S.part_subset_set q hp, hR _ (S.part_subset_set q hp) _ (S'.part_subset_set q' hp') rfl⟩
  have hx : (fun i : Fin n => pts i 0) = fun i : Fin n => pts' i 0 := by
    refine (StrictMono.range_inj (f := fun i : Fin n => pts i 0) (g := fun i : Fin n => pts' i 0)
      (fun a b hab => h₁.2.1 a.2 b.2 hab) fun a b hab => h₂.2.1 a.2 b.2 hab).1 ?_
    have key : ∀ f : ℕ → Space, range (fun i : Fin n => f i 0) = (· 0) '' (f '' Iio n) :=
      fun f => by
        ext x
        simp [Fin.exists_iff]
    rw [key, key, ← h₁.1, ← h₂.1, he]
  have hjj : pts' j = pts j := by
    obtain ⟨i, hi, hi'⟩ := h₂.1.subset (he.subset (h₁.1.symm.subset (mem_image_of_mem pts hj)))
    have : i = j := h₂.2.1.injOn hi hj
      ((congrArg (· 0) hi').trans (congrFun hx ⟨j, hj⟩))
    exact this ▸ hi'
  exact ⟨_, h₁.2.2 j hj q hp, h₂.2.2 j hj q' (hjj ▸ hp')⟩

end Shadow

variable {Z : κ → Set Space} {P : SpacePicture κ Coupon}

/-- The strands of a picture shadow pieces. -/
def shadowOfStrands (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) {n : ℕ} {e : Fin n → TangleEnd κ}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ)
    (hlt : ∀ i, lo i < hi i) (l : List (κ × (ℝ → Space))) (hl : ∀ g ∈ l, Continuous g.2)
    (f : Fin n → Fin l.length) (hf : Surjective f) (hcol : ∀ i, (l.get (f i)).1 = (e i).1)
    (hmeet : ∀ i i', i ≠ i' → ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo i') (hi i') →
      γ i y = γ i' y → f i = f i') :
    Shadow Z P.ribbonSet (pieceSet l) where
  Index := Fin n
  finite := inferInstance
  part i := γ i '' Icc (lo i) (hi i)
  shade i := (l.get (f i)).2 '' Icc 0 1
  colour i := (e i).1
  isClosed_part i := (isCompact_Icc.image_of_continuousOn (h.1 i)).isClosed
  nonempty_part i := (nonempty_Icc.2 (hlt i).le).image _
  isConnected_shade i := (isConnected_Icc zero_le_one).image _
    (hl _ (List.get_mem l (f i))).continuousOn
  part_subset i := by
    rw [← closure_Ioo (hlt i).ne]
    refine (ContinuousOn.image_closure ?_).trans (closure_minimal ?_ (hZc _))
    · rw [closure_Ioo (hlt i).ne]
      exact h.1 i
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨d, hd, hdy⟩ : γ i y ∈ P.ribbonSet :=
        h.2.2.1.symm.subset (mem_iUnion.2 ⟨i, y, Ioo_subset_Icc_self hy, rfl⟩)
      have := hZ d hd
      rwa [((h.2.2.2 d hd).2 i y hy hdy).1, show d.framed.proj = γ i y from hdy] at this
  iUnion_part := h.2.2.1.symm
  mem_iff c p := by
    constructor
    · rintro ⟨g, hg, rfl, hp⟩
      obtain ⟨m, rfl⟩ := List.get_of_mem hg
      obtain ⟨i, rfl⟩ := hf m
      exact ⟨i, (hcol i).symm, hp⟩
    · rintro ⟨i, rfl, hp⟩
      exact ⟨_, List.get_mem l (f i), hcol i, hp⟩
  meet i i' := by
    rintro ⟨_, ⟨y, hy, rfl⟩, y', hy', e⟩
    rcases eq_or_ne i i' with rfl | hne
    · exact (((nonempty_Icc.2 zero_le_one).image _).mono fun _ hp => ⟨hp, hp⟩)
    obtain rfl : y = y' := by
      rw [← h.2.1 i y hy, ← h.2.1 i' y' hy', e]
    rw [hmeet i i' hne y hy hy' e.symm]
    exact (((nonempty_Icc.2 zero_le_one).image _).mono fun _ hp => ⟨hp, hp⟩)

/-- The ends of strands on a line that they do not pass. -/
lemma endsAt_shadowOfStrands (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) {n : ℕ} {e : Fin n → TangleEnd κ}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ)
    (hlt : ∀ i, lo i < hi i) {l : List (κ × (ℝ → Space))} (hl : ∀ g ∈ l, Continuous g.2)
    {f : Fin n → Fin l.length} (hf : Surjective f) (hcol : ∀ i, (l.get (f i)).1 = (e i).1)
    (hmeet) {z ht : ℝ} {m off : ℕ} (idx : Fin m → Fin n)
    (hside : ∀ i, z ∈ Icc (lo i) (hi i) ↔ i ∈ range idx)
    (hmono : StrictMono fun j => γ (idx j) z 0)
    (hend : ∀ j, endPoint (off + (j : ℕ)) ht ∈ (l.get (f (idx j))).2 '' Icc 0 1) :
    ∃ pts, (shadowOfStrands hZc hZ h hlt l hl f hf hcol hmeet).EndsAt z m off ht pts := by
  refine ⟨fun j => if hj : j < m then γ (idx ⟨j, hj⟩) z else 0, ?_, fun i hi' j hj hij => ?_,
    fun j hj q hq => ?_⟩
  · rw [h.2.2.1]
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hp
      obtain rfl : y = z := (h.2.1 i y hy).symm.trans hz
      obtain ⟨j, rfl⟩ := (hside i).1 hy
      exact ⟨j, j.2, dif_pos j.2⟩
    · rintro ⟨j, hj, rfl⟩
      have hz := (hside _).2 (mem_range_self (⟨j, hj⟩ : Fin m))
      simp only [dif_pos (show j < m from hj)]
      exact ⟨mem_iUnion.2 ⟨_, mem_image_of_mem _ hz⟩, h.2.1 _ z hz⟩
  · simp only [dif_pos (show i < m from hi'), dif_pos (show j < m from hj)]
    exact hmono hij
  · simp only [dif_pos hj] at hq
    obtain ⟨y, hy, hy'⟩ := hq
    have hz := (hside _).2 (mem_range_self (⟨j, hj⟩ : Fin m))
    obtain rfl : y = z := by
      rw [← h.2.1 q y hy, hy', h.2.1 _ z hz]
    obtain ⟨j', rfl⟩ := (hside q).1 hy
    obtain rfl : j' = ⟨j, hj⟩ := hmono.injective (congrArg (fun p : Space => p 0) hy')
    exact hend ⟨j, hj⟩

/-! ### The pieces -/

lemma image_orientPiece (a : TangleEnd κ) (g : ℝ → Space) :
    (orientPiece a g).2 '' Icc 0 1 = g '' Icc 0 1 := by
  obtain ⟨c, _ | _⟩ := a
  · show (fun t => g (1 - t)) '' Icc 0 1 = _
    rw [← image_image g fun t => 1 - t, image_const_sub_Icc]
    norm_num
  · rfl

lemma continuous_orientPiece (a : TangleEnd κ) {g : ℝ → Space} (hg : Continuous g) :
    Continuous (orientPiece a g).2 := by
  obtain ⟨c, _ | _⟩ := a
  · exact hg.comp (continuous_const.sub continuous_id)
  · exact hg

lemma risingCurve_zero (k a b : ℝ) {d : ℝ → ℝ} (hd : d 0 = 0) :
    risingCurve k a b d 0 = !₂[a, 0, k] := by
  simp [risingCurve, hd, SlicedTangle.swell_zero]

lemma risingCurve_one (k a b : ℝ) {d : ℝ → ℝ} (hd : d 1 = 0) :
    risingCurve k a b d 1 = !₂[b, 0, k + 1] := by
  simp [risingCurve, hd, SlicedTangle.swell_one]

lemma contDiff_overDepth : ContDiff ℝ ∞ overDepth :=
  ((RibbonGraphExamples.contDiff_swell).comp (contDiff_const.mul contDiff_id)).neg

lemma strictMono_fin_two {f : Fin 2 → ℝ} (h : f 0 < f 1) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact h

/-- Vertical strands shadow the pieces that keep their order. -/
lemma exists_shadow_vertical (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) {s : List (TangleEnd κ)} {a b : ℝ}
    (hab : a < b) (h : IsVertical P s a b) (k : ℝ) (o o' : ℕ)
    {l : List (κ × (ℝ → Space))} (hl : l = s.mapIdx fun j x =>
      orientPiece x (risingCurve k ((o : ℝ) + (j + 1)) ((o' : ℝ) + (j + 1)) 0)) :
    ∃ S : Shadow Z P.ribbonSet (pieceSet l),
      (∃ pts, S.EndsAt a s.length o k pts) ∧ ∃ pts, S.EndsAt b s.length o' (k + 1) pts := by
  obtain ⟨-, γ, hs, hx⟩ := h
  have hlen : s.length = l.length := by simp [hl]
  have hget : ∀ i : Fin s.length, l.get (finCongr hlen i) = orientPiece s[i]
      (risingCurve k ((o : ℝ) + ((i : ℕ) + 1)) ((o' : ℝ) + ((i : ℕ) + 1)) 0) := fun i => by
    simp [hl]
  have hcont : ∀ g ∈ l, Continuous g.2 := by
    simp only [hl, List.mem_mapIdx]
    rintro _ ⟨j, hj, rfl⟩
    exact continuous_orientPiece _ (SlicedTangle.continuous_risingCurve _ _ _ contDiff_const)
  have hcol : ∀ i : Fin s.length, (l.get (finCongr hlen i)).1 = (s.get i).1 := fun i => by
    rw [hget]; rfl
  have hmeet : ∀ i i', i ≠ i' → ∀ y ∈ Icc a b, y ∈ Icc a b → γ i y = γ i' y →
      finCongr hlen i = finCongr hlen i' := fun i i' hne y hy _ e => by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [absurd (congrArg (fun p : Space => p 0) e) (hx i i' h y hy).ne,
      absurd (congrArg (fun p : Space => p 0) e) (hx i' i h y hy).ne']
  refine ⟨shadowOfStrands hZc hZ hs (fun _ => hab) l hcont _ (finCongr hlen).surjective hcol hmeet,
    endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol hmeet id
      (fun i => iff_of_true ⟨le_rfl, hab.le⟩ ⟨i, rfl⟩)
          (fun i j hij => hx i j hij a (left_mem_Icc.2 hab.le))
      fun j => ?_,
    endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol hmeet id
      (fun i => iff_of_true ⟨hab.le, le_rfl⟩ ⟨i, rfl⟩)
          (fun i j hij => hx i j hij b (right_mem_Icc.2 hab.le))
      fun j => ?_⟩ <;>
    rw [id_eq, hget, image_orientPiece]
  · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [risingCurve_zero _ _ _ rfl, endPoint]
    push_cast
    rw [add_assoc]
  · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [risingCurve_one _ _ _ rfl, endPoint]
    push_cast
    rw [add_assoc]

/-- The strands of a drawn elementary tangle shadow its pieces. -/
lemma exists_shadow_elementary (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) {g : Generator κ Coupon} {a b : ℝ}
    (h : IsElementary P a b g) (k : ℝ) (l : ℕ) :
    ∃ S : Shadow Z P.ribbonSet (pieceSet (g.pieces k l)),
      (∃ pts, S.EndsAt a g.src.length l k pts) ∧ ∃ pts, S.EndsAt b g.tgt.length l (k + 1) pts := by
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, ⟨ham, hmb⟩, hs, hlt, hgt, -, hz⟩ := h
    have hab := ham.trans hmb
    have hcont : ∀ g ∈ (Generator.crossing (Coupon := Coupon) x y o).pieces k l,
        Continuous g.2 := by
      simp only [Generator.pieces, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> refine continuous_orientPiece _
        (SlicedTangle.continuous_risingCurve _ _ _ ?_) <;> cases o
      exacts [contDiff_const, contDiff_overDepth, contDiff_overDepth, contDiff_const]
    have hne : ∀ t ∈ Icc a b, γ 0 t ≠ γ 1 t := fun t ht e => by
      rcases lt_trichotomy t m with h | rfl | h
      · exact (hlt t ⟨ht.1, h⟩).ne (congrArg (fun p : Space => p 0) e)
      · rw [e] at hz
        cases o <;> exact lt_irrefl _ hz
      · exact (hgt t ⟨h, ht.2⟩).ne' (congrArg (fun p : Space => p 0) e)
    have hcol : ∀ i : Fin 2, (((Generator.crossing (Coupon := Coupon) x y o).pieces k l).get i).1 =
        (![x, y] i).1 := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have hmeet : ∀ i i' : Fin 2, i ≠ i' → ∀ t ∈ Icc a b, t ∈ Icc a b → γ i t = γ i' t → i = i' :=
      fun i i' hii t ht _ e => by
        fin_cases i <;> fin_cases i' <;> first | rfl | exact absurd e (hne t ht) |
          exact absurd e.symm (hne t ht)
    have hd : ∀ c : Bool, (cond c overDepth 0) 0 = 0 ∧ (cond c overDepth 0) 1 = 0 := fun c => by
      cases c
      exacts [⟨rfl, rfl⟩, ⟨SlicedTangle.overDepth_zero, SlicedTangle.overDepth_one⟩]
    have h0 : ∀ o : Bool, (if o then overDepth else 0) 0 = 0 ∧ (if o then overDepth else 0) 1 = 0 ∧
        (if o then 0 else overDepth) 0 = 0 ∧ (if o then 0 else overDepth) 1 = 0 := fun o => by
      cases o <;> simp [SlicedTangle.overDepth_zero, SlicedTangle.overDepth_one]
    obtain ⟨d0, d1, d0', d1'⟩ := h0 o
    refine ⟨shadowOfStrands hZc hZ hs (fun _ => hab) _ hcont id surjective_id hcol hmeet,
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol hmeet id
          (fun i => iff_of_true ⟨le_rfl, hab.le⟩ ⟨i, rfl⟩)
        (strictMono_fin_two (hlt a ⟨le_rfl, ham⟩))
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol hmeet (m := 2) ![1, 0]
        (fun i => iff_of_true ⟨hab.le, le_rfl⟩ (by fin_cases i; exacts [⟨1, rfl⟩, ⟨0, rfl⟩]))
        (strictMono_fin_two (hgt b ⟨hmb, le_rfl⟩))
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · show _ ∈ (orientPiece x _).2 '' _
      rw [image_orientPiece]
      exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [risingCurve_zero _ _ _ d0]; simp [endPoint]⟩
    · show _ ∈ (orientPiece y _).2 '' _
      rw [image_orientPiece]
      exact ⟨0, left_mem_Icc.2 zero_le_one, by
        rw [risingCurve_zero _ _ _ d0']; simp [endPoint]; ring⟩
    · show _ ∈ (orientPiece y _).2 '' _
      rw [image_orientPiece]
      exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [risingCurve_one _ _ _ d1']; simp [endPoint]⟩
    · show _ ∈ (orientPiece x _).2 '' _
      rw [image_orientPiece]
      exact ⟨1, right_mem_Icc.2 zero_le_one, by
        rw [risingCurve_one _ _ _ d1]; simp [endPoint]; ring⟩
  | cup x =>
    obtain ⟨-, γ, m, ⟨ham, hmb⟩, hs, -, hgt⟩ := h
    have hcont : ∀ g ∈ (Generator.cup (Coupon := Coupon) x).pieces k l, Continuous g.2 := by
      simp only [Generator.pieces, List.mem_singleton]
      rintro _ rfl
      exact continuous_orientPiece _ (SlicedTangle.continuous_cupCurve _ _)
    have hf : Surjective fun _ : Fin 2 =>
        (⟨0, Nat.one_pos⟩ : Fin ((Generator.cup (Coupon := Coupon) x).pieces k l).length) :=
      fun i => ⟨0, Fin.ext (by have := i.2; simp [Generator.pieces] at this ⊢; omega)⟩
    have hcol : ∀ i : Fin 2, (((Generator.cup (Coupon := Coupon) x).pieces k l).get
        ⟨0, Nat.one_pos⟩).1 = (![x, x.flip] i).1 := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    refine ⟨shadowOfStrands hZc hZ hs (fun _ => hmb) _ hcont _ hf hcol fun _ _ _ _ _ _ _ => rfl,
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol _ Fin.elim0
        (fun i => ⟨fun h => absurd h.1 ham.not_ge, fun ⟨j, _⟩ => j.elim0⟩) (fun j => j.elim0)
        fun j => j.elim0,
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol _ id
        (fun i => iff_of_true ⟨hmb.le, le_rfl⟩ ⟨i, rfl⟩)
        (strictMono_fin_two (hgt b ⟨hmb, le_rfl⟩))
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;>
      (show _ ∈ (orientPiece x.flip (cupCurve k (l + 1))).2 '' _
       rw [image_orientPiece])
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by
        simp [cupCurve, endPoint, SlicedTangle.swell_zero]⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by
        simp [cupCurve, endPoint, SlicedTangle.swell_one]⟩
  | cap x =>
    obtain ⟨-, γ, m, ⟨ham, hmb⟩, hs, -, hlt⟩ := h
    have hcont : ∀ g ∈ (Generator.cap (Coupon := Coupon) x).pieces k l, Continuous g.2 := by
      simp only [Generator.pieces, List.mem_singleton]
      rintro _ rfl
      exact continuous_orientPiece _ (SlicedTangle.continuous_capCurve _ _)
    have hf : Surjective fun _ : Fin 2 =>
        (⟨0, Nat.one_pos⟩ : Fin ((Generator.cap (Coupon := Coupon) x).pieces k l).length) :=
      fun i => ⟨0, Fin.ext (by have := i.2; simp [Generator.pieces] at this ⊢; omega)⟩
    have hcol : ∀ i : Fin 2, (((Generator.cap (Coupon := Coupon) x).pieces k l).get
        ⟨0, Nat.one_pos⟩).1 = (![x, x.flip] i).1 := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    refine ⟨shadowOfStrands hZc hZ hs (fun _ => ham) _ hcont _ hf hcol fun _ _ _ _ _ _ _ => rfl,
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol _ id
        (fun i => iff_of_true ⟨le_rfl, ham.le⟩ ⟨i, rfl⟩)
        (strictMono_fin_two (hlt a ⟨le_rfl, ham⟩))
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
      endsAt_shadowOfStrands hZc hZ hs _ hcont _ hcol _ Fin.elim0
        (fun i => ⟨fun h => absurd h.2 hmb.not_ge, fun ⟨j, _⟩ => j.elim0⟩) (fun j => j.elim0)
        fun j => j.elim0⟩ <;>
      (show _ ∈ (orientPiece x (capCurve k (l + 1))).2 '' _
       rw [image_orientPiece])
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by
        simp [capCurve, endPoint, SlicedTangle.swell_zero]⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by
        simp [capCurve, endPoint, SlicedTangle.swell_one]⟩
  | @coupon s t box =>
    obtain ⟨o, r, w, γ, -, hw, hao, hob, -, hs, -, -, hbot, htop⟩ := h
    set L := (Generator.coupon (Coupon := Coupon) box).pieces k l with hL
    have hlen : s.length + t.length = L.length := by simp [hL, Generator.pieces]
    have hcont : ∀ g ∈ L, Continuous g.2 := by
      simp only [hL, Generator.pieces, List.mem_append, List.mem_mapIdx]
      rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> refine continuous_orientPiece _ ?_
      · exact (RibbonGraphExamples.contDiff_vec (contDiff_const.add (contDiff_const.mul
          RibbonGraphExamples.contDiff_swell)) contDiff_const
          (contDiff_const.add (contDiff_id.div_const _))).continuous
      · exact (RibbonGraphExamples.contDiff_vec (contDiff_const.add (contDiff_const.mul
          RibbonGraphExamples.contDiff_swell)) contDiff_const
          (contDiff_const.add (contDiff_id.div_const _))).continuous
    have hlt : ∀ i, Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => o 1 + w) i <
        Fin.append (fun _ : Fin s.length => o 1) (fun _ : Fin t.length => b) i :=
      Fin.addCases (by simp [hao]) (by simp [hob])
    have hcol : ∀ i, (L.get (finCongr hlen i)).1 = (Fin.append s.get t.get i).1 :=
      Fin.addCases (fun i => by simp [hL, Generator.pieces, List.getElem_append_left, orientPiece])
        fun i => by simp [hL, Generator.pieces, List.getElem_append_right, orientPiece]
    have hmeet : ∀ i i', i ≠ i' → ∀ y ∈ Icc
        (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => o 1 + w) i)
        (Fin.append (fun _ : Fin s.length => o 1) (fun _ : Fin t.length => b) i), y ∈ Icc
        (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => o 1 + w) i')
        (Fin.append (fun _ : Fin s.length => o 1) (fun _ : Fin t.length => b) i') →
        γ i y = γ i' y → finCongr hlen i = finCongr hlen i' := fun i i' hne y hy hy' e => by
      replace e := congrArg (fun p : Space => p 0) e
      induction i using Fin.addCases with
      | left i => induction i' using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left] at hy
          rcases lt_or_gt_of_ne (fun h : i = i' => hne (h ▸ rfl)) with h | h
          exacts [absurd e (hbot i i' h y hy).ne, absurd e (hbot i' i h y hy).ne']
        | right i' =>
          simp only [Fin.append_left, Fin.append_right] at hy hy'
          linarith [hy.2, hy'.1]
      | right i => induction i' using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left, Fin.append_right] at hy hy'
          linarith [hy'.2, hy.1]
        | right i' =>
          simp only [Fin.append_right] at hy
          rcases lt_or_gt_of_ne (fun h : i = i' => hne (h ▸ rfl)) with h | h
          exacts [absurd e (htop i i' h y hy).ne, absurd e (htop i' i h y hy).ne']
    refine ⟨shadowOfStrands hZc hZ hs hlt L hcont _ (finCongr hlen).surjective hcol hmeet,
      endsAt_shadowOfStrands (m := s.length) hZc hZ hs _ hcont _ hcol _ (Fin.castAdd t.length)
        (Fin.addCases (fun i => by simp [hao.le]) fun i => ?sideA)
        (fun i j hij => hbot i j hij a ⟨le_rfl, hao.le⟩) (fun j => ?endA),
      endsAt_shadowOfStrands (m := t.length) hZc hZ hs _ hcont _ hcol _ (Fin.natAdd s.length)
        (Fin.addCases (fun i => ?sideB) fun i => by simp [hob.le])
        (fun i j hij => htop i j hij b ⟨hob.le, le_rfl⟩) (fun j => ?endB)⟩
    case sideA =>
      simp only [Fin.append_right, mem_Icc, mem_range]
      exact ⟨fun h => by linarith, fun ⟨j, hj⟩ => by
        have := congrArg Fin.val hj; simp at this; omega⟩
    case endA =>
      have := (show (L.get (finCongr hlen (Fin.castAdd t.length j))) = orientPiece s[j] _ by
        simp [hL, Generator.pieces, List.getElem_append_left]; rfl)
      rw [this, image_orientPiece]
      exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [endPoint, SlicedTangle.swell_zero]; ring⟩
    case sideB =>
      simp only [Fin.append_left, mem_Icc, mem_range]
      exact ⟨fun h => by linarith, fun ⟨j, hj⟩ => by
        have := congrArg Fin.val hj; simp at this; omega⟩
    case endB =>
      have := (show (L.get (finCongr hlen (Fin.natAdd s.length j))) = orientPiece t[j] _ by
        simp [hL, Generator.pieces, List.getElem_append_right]; rfl)
      rw [this, image_orientPiece]
      exact ⟨1, right_mem_Icc.2 zero_le_one, by
        simp [endPoint, SlicedTangle.swell_one]; constructor <;> ring⟩

/-- The strands of a drawn slice shadow its pieces. -/
lemma exists_shadow_slice (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) {x : Slice κ Coupon} {a b : ℝ}
    (hab : a < b) (h : IsSlice P x a b) (k : ℕ) :
    ∃ S : Shadow Z (P.ribbonSet ∩ {p | p 1 ∈ Icc a b}) (pieceSet (x.pieces k)),
      (∃ pts, S.EndsAt a x.src.length 0 k pts) ∧
        ∃ pts, S.EndsAt b x.tgt.length 0 (k + 1) pts := by
  obtain ⟨p, q, -, -, hpq, havoid, hl, hm, hr⟩ := h
  obtain ⟨S₁, ⟨_, a₁⟩, ⟨_, b₁⟩⟩ := exists_shadow_vertical (l := x.left.mapIdx fun j e =>
    orientPiece e (risingCurve k (j + 1) (j + 1) 0)) hZc
    (fun d (hd : d ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbons) => hZ d hd.1)
        hab hl k 0 0 (by simp)
  obtain ⟨S₂, ⟨_, a₂⟩, ⟨_, b₂⟩⟩ := exists_shadow_elementary hZc
    (fun d (hd : d ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q
        (z 1)}).ribbons) => hZ d hd.1) hm k x.left.length
  obtain ⟨S₃, ⟨_, a₃⟩, ⟨_, b₃⟩⟩ := exists_shadow_vertical (l := x.right.mapIdx fun j e =>
    orientPiece e (risingCurve k (x.left.length + x.gen.src.length + (j + 1))
      (x.left.length + x.gen.tgt.length + (j + 1)) 0)) hZc
    (fun d (hd : d ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbons) => hZ d hd.1)
        hab hr k
    (x.left.length + x.gen.src.length) (x.left.length + x.gen.tgt.length) (by push_cast; rfl)
  have d₁ : ∀ z ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet,
      ∀ z' ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbonSet, z 1
          = z' 1 → z 0 < z' 0 := by
    simp only [restrict_ribbonSet]
    intro z hz z' hz' e
    have h1 := hz.2.2
    rw [e] at h1
    exact h1.trans hz'.2.2.1
  have d₂ : ∀ z ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet ∪
      (P.restrict {z : Space | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbonSet,
      ∀ z' ∈ (P.restrict {z : Space | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbonSet, z 1 = z' 1 → z 0 <
          z' 0 := by
    simp only [restrict_ribbonSet]
    intro z hz z' hz' e
    have h2 : q (z 1) < z' 0 := e ▸ hz'.2.2
    rcases hz with hz | hz
    · exact (hz.2.2.trans (hpq _ hz.2.1)).trans h2
    · exact hz.2.2.2.trans h2
  have c₁ : ∀ i j, (S₁.part i ∩ S₂.part j).Nonempty → (S₁.shade i ∩ S₂.shade j).Nonempty :=
    fun i j ⟨z, h1, h2⟩ => absurd
      (d₁ z (S₁.part_subset_set i h1) z (S₂.part_subset_set j h2) rfl) (lt_irrefl _)
  let S₁₂ := S₁.union S₂ c₁
  have c₂ : ∀ i j, (S₁₂.part i ∩ S₃.part j).Nonempty → (S₁₂.shade i ∩ S₃.shade j).Nonempty :=
    fun i j ⟨z, h1, h2⟩ => absurd
      (d₂ z (S₁₂.part_subset_set i h1) z (S₃.part_subset_set j h2) rfl) (lt_irrefl _)
  have e₁ := (a₁.union (off := 0) (by simpa using a₂)
    (fun z hz z' hz' h h' => d₁ z hz z' hz' (h.trans h'.symm)) c₁).union (S' := S₃)
    (by simpa using a₃) (fun z hz z' hz' h h' => d₂ z hz z' hz' (h.trans h'.symm)) c₂
  have e₂ := (b₁.union (off := 0) (by simpa using b₂)
    (fun z hz z' hz' h h' => d₁ z hz z' hz' (h.trans h'.symm)) c₁).union (S' := S₃)
    (by simpa using b₃) (fun z hz z' hz' h h' => d₂ z hz z' hz' (h.trans h'.symm)) c₂
  have hR : P.ribbonSet ∩ {z | z 1 ∈ Icc a b} =
      (P.restrict {z : Space | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet ∪
      (P.restrict {z : Space | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbonSet ∪
          (P.restrict {z : Space | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbonSet := by
    simp only [restrict_ribbonSet]
    ext z
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    refine ⟨fun ⟨h, hI⟩ => ?_, by tauto⟩
    obtain ⟨h1, h2⟩ := havoid z (.inl h) hI
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact .inl (.inl ⟨h, hI, h1⟩)
    rcases lt_or_gt_of_ne h2 with h2 | h2
    exacts [.inl (.inr ⟨h, hI, h1, h2⟩), .inr ⟨h, hI, h2⟩]
  rw [hR, Slice.pieces, pieceSet_append, pieceSet_append, Slice.src, Slice.tgt,
    List.length_append, List.length_append, List.length_append, List.length_append]
  exact ⟨S₁₂.union S₃ c₂, ⟨_, by rw [← add_assoc]; exact e₁⟩, ⟨_, by rw [← add_assoc]; exact e₂⟩⟩

/-- The strands of a drawn word shadow its pieces. -/
lemma exists_shadow_word (hZc : ∀ c, IsClosed (Z c))
    (hZ : ∀ d ∈ P.ribbons, d.framed.proj ∈ Z d.colour) (w : List (Slice κ Coupon)) :
    ∀ {s : List (TangleEnd κ)} {a b : ℝ} (k : ℕ), SlicedTangle.IsPath s w [] → a < b →
      IsWordPicture P w s a b →
      ∃ S : Shadow Z (P.ribbonSet ∩ {p | p 1 ∈ Icc a b})
          (pieceSet ((w.mapIdx fun i x => x.pieces (k + i)).flatten)),
        ∃ pts, S.EndsAt a s.length 0 k pts := by
  induction w with
  | nil =>
    intro s a b k hs hab h
    obtain rfl : s = [] := hs
    obtain ⟨-, γ, ⟨-, -, hset, -⟩, -⟩ := h
    have : IsEmpty (Fin ([] : List (TangleEnd κ)).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [restrict_ribbonSet, iUnion_of_empty] at hset
    rw [hset, show pieceSet (([] : List (Slice κ Coupon)).mapIdx fun i x =>
      x.pieces (k + i)).flatten = fun _ => ∅ by funext c; simp [pieceSet]]
    exact ⟨Shadow.empty, fun _ => 0, by simp, by simp [StrictMonoOn], by simp⟩
  | cons x w ih =>
    intro s a b k hs hab h
    obtain ⟨c, ⟨hac, hcb⟩, hx, hw⟩ := h
    obtain ⟨S, ⟨pa, ha⟩, ⟨pc, hc⟩⟩ := exists_shadow_slice hZc hZ hac hx k
    obtain ⟨S', pc', hc'⟩ := ih (k + 1) hs.2 hcb hw
    push_cast at hc'
    have hline : ∀ {u v : ℝ}, c ∈ Icc u v → P.ribbonSet ∩ {p | p 1 ∈ Icc u v} ∩ {p | p 1 = c} =
        P.ribbonSet ∩ {p | p 1 = c} := fun hu => by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hu⟩, h.2⟩⟩
    have hmeet := Shadow.meet_of_endsAt (S := S) (S' := S')
      (fun p hp p' hp' e => le_antisymm hp.2.2 (e ▸ hp'.2.1)) hc hc'
      ((hline ⟨hac.le, le_rfl⟩).trans (hline ⟨le_rfl, hcb.le⟩).symm)
    have hR : P.ribbonSet ∩ {p | p 1 ∈ Icc a b} = P.ribbonSet ∩ {p | p 1 ∈ Icc a c} ∪
        P.ribbonSet ∩ {p | p 1 ∈ Icc c b} := by
      ext p
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, ← and_or_left, ← mem_union (x := p 1),
        Icc_union_Icc_eq_Icc hac.le hcb.le]
    rw [hR, List.mapIdx_cons, List.flatten_cons, pieceSet_append]
    rw [show (fun i (y : Slice κ Coupon) => y.pieces (k + (i + 1))) = fun i y => y.pieces
        (k + 1 + i)
      from funext fun i => by rw [Nat.add_right_comm]; rfl]
    refine ⟨S.union S' hmeet, pa, ?_, hs.1 ▸ ha.2.1, fun j hj q hq => ?_⟩
    · rw [← hs.1, union_inter_distrib_right, ha.1, union_eq_left.2]
      rintro p ⟨hp, hp'⟩
      exact absurd (hp.2.1.trans hp'.le) hac.not_ge
    · rcases q with q | q
      · exact ha.2.2 j (hs.1 ▸ hj) q hq
      · have h1 := (ha.1.symm.subset (mem_image_of_mem pa (show j ∈ Iio _ from hs.1 ▸ hj))).2
        exact absurd ((S'.part_subset_set q hq).2.1.trans h1.le) hac.not_ge

/-- Connected strands of one colour are drawn connected: if the strands of colour `c` of a graph
with the drawn diagram `d` form a connected set, so do the points that `d` draws in colour `c`. -/
theorem isConnected_coloured_of_isDrawing {G : RibbonTangle.Tangle κ Coupon}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph G) d) (c : κ)
    (hc : IsConnected {p | ∃ e, G.strandColour e = c ∧ p ∈ G.curve e '' G.domain e}) :
    IsConnected {p | ∃ v, (c, p, v) ∈ d.drawnStrands} := by
  classical
  set Z : κ → Set Space := fun c => {p | ∃ e, G.strandColour e = c ∧ p ∈ G.curve e '' G.domain e}
  have hcompact : ∀ e, IsClosed (G.curve e '' G.domain e) := fun e => by
    refine IsCompact.isClosed ?_
    have hcont := (RibbonTangle.contDiffOn_curve G e).continuousOn
    rcases e with i | i
    · have hper : Periodic (G.curve (.inl i)) 1 := fun t =>
        congrArg Bundle.TotalSpace.proj (G.isFramedLinkBand.periodic i t)
      show IsCompact (G.curve _ '' univ)
      rw [image_univ, ← hper.image_Icc one_pos 0]
      exact isCompact_Icc.image_of_continuousOn (hcont.mono (subset_univ _))
    · exact isCompact_Icc.image_of_continuousOn hcont
  have hZc : ∀ c, IsClosed (Z c) := fun c => by
    have : Z c = ⋃ e ∈ {e | G.strandColour e = c}, G.curve e '' G.domain e := by
      ext p
      simp [Z]
    rw [this]
    exact Finite.isClosed_biUnion (toFinite _) fun e _ => hcompact e
  have hdisj : ∀ {c c' p}, p ∈ Z c → p ∈ Z c' → c = c' := fun {c c' p} hp hp' => by
    obtain ⟨e, rfl, t, ht, rfl⟩ := hp
    obtain ⟨e', rfl, t', ht', he⟩ := hp'
    rw [(G.exists_shift_of_curve_eq ht ht' he.symm).1]
  have hZ : ∀ r ∈ (RibbonPicture.ofGraph G).ribbons, r.framed.proj ∈ Z r.colour := by
    rintro r ⟨e, t, ht, s, -, rfl⟩
    exact ⟨e, rfl, t, ht, rfl⟩
  obtain ⟨S, -⟩ := exists_shadow_word hZc hZ d.slices 0 d.isPath (by norm_num) hd.2.1
  simp only [zero_add] at S
  have hK : {p | ∃ v, (c, p, v) ∈ d.drawnStrands} =
      ⋃ q ∈ {q | S.colour q = c}, S.shade q := by
    ext p
    rw [mem_iUnion₂]
    simp only [mem_ofPred_eq, exists_prop]
    rw [← S.mem_iff]
    simp only [pieceSet, SlicedTangle.drawnStrands, SlicedTangle.pieces_of_closed, mem_ofPred_eq,
      mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨v, γ, hγ, u, hu, h1, h2, -⟩
      exact ⟨γ, hγ, h1.symm, u, hu, h2.symm⟩
    · rintro ⟨γ, hγ, rfl, u, hu, rfl⟩
      exact ⟨_, γ, hγ, u, hu, rfl, rfl, rfl⟩
  have hcover : Z c ⊆ ⋃ q ∈ {q | S.colour q = c}, S.part q := by
    intro p hp
    obtain ⟨e, he, t, ht, rfl⟩ := id hp
    have hmem : (G.band e t, (⟨G.curve e t, (1 : ℝ) • G.velocity e t⟩ :
        TangentBundle (𝓡 3) Space), G.strandColour e) ∈ (RibbonPicture.ofGraph G).ribbons :=
      ⟨e, t, ht, 1, one_pos, rfl⟩
    have hpm : G.curve e t ∈ (RibbonPicture.ofGraph G).ribbonSet := ⟨_, hmem, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, G.curve e t ∈ S.part q := mem_iUnion.1 (S.iUnion_part.symm.subset
      ⟨hpm, abs_le.1 (hd.1 _ (.inl hpm)).2.1⟩)
    exact mem_biUnion (hdisj (S.part_subset q hq) hp) hq
  have := S.finite
  rw [hK]
  have hne : {q | S.colour q = c}.Nonempty := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq⟩
  refine IsConnected.biUnion_of_reflTransGen hne (fun q _ => S.isConnected_shade q) fun i hi j hj =>
    ?_
  let A : Set S.Index := {q | Relation.ReflTransGen
    (fun i j => (S.shade i ∩ S.shade j).Nonempty ∧ i ∈ {q | S.colour q = c}) i q}
  by_contra hij
  obtain ⟨p, hp, hpA, hpB⟩ := isPreconnected_closed_iff.1 hc.isPreconnected
    (⋃ q ∈ {q | S.colour q = c} ∩ A, S.part q) (⋃ q ∈ {q | S.colour q = c} \ A, S.part q)
    (Finite.isClosed_biUnion (toFinite _) fun q _ => S.isClosed_part q)
    (Finite.isClosed_biUnion (toFinite _) fun q _ => S.isClosed_part q)
    (fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcover hp)
      by_cases hA : q ∈ A
      exacts [.inl (mem_biUnion ⟨hq, hA⟩ hpq), .inr (mem_biUnion ⟨hq, hA⟩ hpq)])
    (by
      obtain ⟨z, hz⟩ := S.nonempty_part i
      exact ⟨z, hi ▸ S.part_subset i hz, mem_biUnion ⟨hi, .refl⟩ hz⟩)
    (by
      obtain ⟨z, hz⟩ := S.nonempty_part j
      exact ⟨z, hj ▸ S.part_subset j hz, mem_biUnion ⟨hj, hij⟩ hz⟩)
  obtain ⟨q, ⟨hq, hqA⟩, hpq⟩ := mem_iUnion₂.1 hpA
  obtain ⟨q', ⟨-, hq'A⟩, hpq'⟩ := mem_iUnion₂.1 hpB
  exact hq'A (Relation.ReflTransGen.tail hqA ⟨S.meet q q' ⟨p, hpq, hpq'⟩, hq⟩)

/-- A graph with the drawn diagram has a strand when the diagram has a slice and no coupon. -/
theorem exists_strand_of_isDrawing {G : RibbonTangle.Tangle κ Coupon}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph G) d)
    (hne : d.slices ≠ [])
    (hno : ∀ x ∈ d.slices, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t),
      x.gen = Generator.coupon box → False) : Nonempty G.Strand := by
  obtain ⟨x, w, hw⟩ := List.exists_cons_of_ne_nil hne
  have hword := hd.2.1
  rw [hw] at hword
  obtain ⟨c, -, ⟨_, _, -, -, -, -, -, hm, -⟩, -⟩ := hword
  obtain ⟨lo, hi, γ, e, hle, hs⟩ : ∃ (lo hi : Fin 2 → ℝ) (γ : Fin 2 → ℝ → Space)
      (e : Fin 2 → TangleEnd κ), lo 0 ≤ hi 0 ∧ ∃ U, IsStrands
        ((RibbonPicture.ofGraph G).restrict U) e lo hi γ := by
    rcases hg : x.gen with ⟨a, b, o⟩ | ⟨a⟩ | ⟨a⟩ | ⟨box⟩ <;> rw [hg] at hm
    · obtain ⟨-, γ, m, ⟨h1, h2⟩, hs, -⟩ := hm
      exact ⟨_, _, γ, _, (h1.trans h2).le, _, hs⟩
    · obtain ⟨-, γ, m, ⟨h1, h2⟩, hs, -⟩ := hm
      exact ⟨_, _, γ, _, h2.le, _, hs⟩
    · obtain ⟨-, γ, m, ⟨h1, h2⟩, hs, -⟩ := hm
      exact ⟨_, _, γ, _, h1.le, _, hs⟩
    · exact (hno x (hw ▸ List.mem_cons_self) _ _ box hg).elim
  obtain ⟨U, hs⟩ := hs
  obtain ⟨r, ⟨⟨e', -⟩, -⟩, -⟩ := hs.2.2.1.symm.subset
    (mem_iUnion.2 ⟨0, lo 0, left_mem_Icc.2 hle, rfl⟩)
  exact ⟨e'⟩

end Canon.Skein.RibbonLevel

end
