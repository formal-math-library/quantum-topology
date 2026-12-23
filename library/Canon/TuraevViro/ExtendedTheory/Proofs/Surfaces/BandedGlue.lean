/-
Two pieces glued along the prism over their common end form a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.KeptPart
import Canon.Lemmas.Triangulation.PrismTriangulation
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Bands

/-!
# Two pieces and the prism between them

When a coherent complex is made of two coherent pieces, the second before the first, and of the
prism over a closed triangulated curve between rims of the two, it is banded: its part is the
union of the two pieces, and the successor on the rims follows the free darts of the second piece.

## Main definitions

* `TuraevViro.Surfaces.IsRim`: a closed curve along which a piece ends.
* `TuraevViro.Surfaces.partOrientation`: the orientations on a part.

## Main results

* `TuraevViro.Surfaces.IsRim.exists_successor`: the successor on a rim.
* `TuraevViro.Surfaces.exists_isBanded`: **the glued complex is banded.**
-/

open PreAbstractSimplicialComplex Relation TuraevViro.Excision TriangulationB

noncomputable section

namespace TuraevViro.Surfaces

variable {n nA nR N : ℕ} {J : Type} {Y : Type*} [TopologicalSpace Y] {E : TriangulationB Y}

/-- The rim `ι` of a piece carries a closed curve `E`: every edge of it is free in one direction
and the free darts that start on the rim follow its edges. -/
structure IsRim (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (E : TriangulationB Y) (ι : Fin E.numVertices → Fin n) : Prop where
  strictMono : StrictMono ι
  mem_iff : ∀ s, s.image ι ∈ K.faces ↔ s ∈ E.faces
  free_or : ∀ u w, u ≠ w → {u, w} ∈ E.faces → ∀ d : K.Dart, d.1 = (ι u, ι w) →
    IsFree P d ∨ IsFree P d.swap
  end_of_free : ∀ d : K.Dart, IsFree P d → ∀ u, d.1.1 = ι u →
    ∃ w, d.1.2 = ι w ∧ u ≠ w ∧ {u, w} ∈ E.faces
  exists_edge : ∀ u, ∃ w, u ≠ w ∧ {u, w} ∈ E.faces

/-- The orientations of the triangles of a part. -/
def partOrientation (P : Set (Fin 3 → Fin n)) (K₀ : PreAbstractSimplicialComplex (Fin n)) :
    Set (Fin 3 → Fin n) :=
  {s | s ∈ P ∧ {s 0, s 1, s 2} ∈ K₀.faces}

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {KA : PreAbstractSimplicialComplex (Fin nA)} {PA : Set (Fin 3 → Fin nA)}
  {KR : PreAbstractSimplicialComplex (Fin nR)} {PR : Set (Fin 3 → Fin nR)}

/-- **The successor on a rim**, along the free darts. -/
theorem IsRim.exists_successor {ι : Fin E.numVertices → Fin n} (h : IsRim K P E ι)
    (hc : IsCoherent K P) : ∃ nxt : Equiv.Perm (Fin E.numVertices),
      (∀ u, ∃ d : K.Dart, IsFree P d ∧ d.1 = (ι u, ι (nxt u))) ∧
      (∀ u, u ≠ nxt u ∧ {u, nxt u} ∈ E.faces) ∧
      ∀ u w, u ≠ w → {u, w} ∈ E.faces → nxt u = w ∨ nxt w = u := by
  classical
  have hdart : ∀ u w, u ≠ w → {u, w} ∈ E.faces → ∃ d : K.Dart, d.1 = (ι u, ι w) := fun u w hne he =>
    ⟨⟨(ι u, ι w), h.strictMono.injective.ne hne, by
      have := (h.mem_iff _).2 he
      rwa [Finset.image_insert, Finset.image_singleton] at this⟩, rfl⟩
  have hout : ∀ u, ∃ w, ∃ d : K.Dart, IsFree P d ∧ d.1 = (ι u, ι w) := fun u => by
    obtain ⟨x, hux, hxe⟩ := h.exists_edge u
    obtain ⟨d, hd⟩ := hdart u x hux hxe
    rcases h.free_or u x hux hxe d hd with hf | hf
    · exact ⟨x, d, hf, hd⟩
    · obtain ⟨f, hf₁, hf₂⟩ := (hc.existsUnique_free_out hf).1
      have hfu : f.1.1 = ι u := hf₂.trans (congrArg Prod.fst hd)
      obtain ⟨w, hw, -⟩ := h.end_of_free f hf₁ u hfu
      exact ⟨w, f, hf₁, Prod.ext hfu hw⟩
  choose nx dn hfree hdn using hout
  have hinj : Function.Injective nx := fun u u' he => h.strictMono.injective (by
    have := (hc.existsUnique_free_out (hfree u)).2 (dn u') (hfree u') (by rw [hdn, hdn, he])
    exact ((congrArg Prod.fst (hdn u')).symm.trans ((congrArg (fun d : K.Dart => d.1.1) this).trans
      (congrArg Prod.fst (hdn u)))).symm)
  refine ⟨Equiv.ofBijective nx hinj.bijective_of_finite, fun u => ⟨dn u, hfree u, hdn u⟩,
    fun u => ?_, fun u w hne he => ?_⟩
  · obtain ⟨w, hw, hne, he⟩ := h.end_of_free _ (hfree u) u (congrArg Prod.fst (hdn u))
    obtain rfl : nx u = w := h.strictMono.injective ((congrArg Prod.snd (hdn u)).symm.trans hw)
    exact ⟨hne, he⟩
  · obtain ⟨d, hd⟩ := hdart u w hne he
    have huniq : ∀ (d : K.Dart) (a b : Fin E.numVertices), IsFree P d → d.1 = (ι a, ι b) →
        nx a = b := fun d a b hf hd => h.strictMono.injective (by
      have hda := hc.freeUnique d (dn a) hf (hfree a) (by rw [hd, hdn])
      exact ((congrArg Prod.snd hd).symm.trans ((congrArg (fun d : K.Dart => d.1.2) hda).trans
        (congrArg Prod.snd (hdn a)))).symm)
    rcases h.free_or u w hne he d hd with hf | hf
    · exact Or.inl (huniq d u w hf hd)
    · exact Or.inr (huniq d.swap w u hf (congrArg Prod.swap hd))

/-- The successor on a rim is the only one along the free darts. -/
theorem IsRim.successor_unique {ι : Fin E.numVertices → Fin n} (h : IsRim K P E ι)
    (hc : IsCoherent K P) {nxt nxt' : Equiv.Perm (Fin E.numVertices)}
    (h₁ : ∀ u, ∃ d : K.Dart, IsFree P d ∧ d.1 = (ι u, ι (nxt u)))
    (h₂ : ∀ u, ∃ d : K.Dart, IsFree P d ∧ d.1 = (ι u, ι (nxt' u))) : nxt = nxt' :=
  Equiv.ext fun u => by
    obtain ⟨d, hd, he⟩ := h₁ u
    obtain ⟨d', hd', he'⟩ := h₂ u
    obtain rfl := hc.freeUnique d d' hd hd' (by rw [he, he'])
    exact h.strictMono.injective (congrArg Prod.snd (he.symm.trans he'))

/-- Positive triples of a piece are exactly those which are positive in the whole. -/
theorem orientation_iff_of_map {g : Fin nA → Fin n}
    (hC : IsCoherent K P) (hA : IsCoherent KA PA)
    (hmap : ∀ a b c, ![a, b, c] ∈ PA → ![g a, g b, g c] ∈ P) {a b c : Fin nA}
    (hf : {a, b, c} ∈ KA.faces) : ![g a, g b, g c] ∈ P ↔ ![a, b, c] ∈ PA := by
  refine ⟨fun hp => ?_, hmap a b c⟩
  obtain ⟨hab, hac, hbc, -⟩ := hC.triangle _ _ _ hp
  exact (hA.positive a b c (ne_of_apply_ne g hab) (ne_of_apply_ne g hac) (ne_of_apply_ne g hbc)
    hf).resolve_right fun hq => hC.asymm _ _ _ hp (hmap a c b hq)

/-- A union of two separated pieces looks like one of them at its vertices. -/
theorem isStarMap_part {g : Fin nA → Fin n} {g' : Fin nR → Fin n} (hg : Function.Injective g)
    (hne : ∀ x y, g x ≠ g' y) (hC : IsCoherent K P) (hA : IsCoherent KA PA)
    (hmap : ∀ a b c, ![a, b, c] ∈ PA → ![g a, g b, g c] ∈ P)
    {K₀ : PreAbstractSimplicialComplex (Fin n)}
    (hK₀ : ∀ s, s ∈ K₀.faces ↔ (∃ t ∈ KA.faces, t.image g = s) ∨ ∃ t ∈ KR.faces, t.image g' = s)
    (x : Fin nA) : IsStarMap K₀ (partOrientation P K₀) KA PA g x where
  injective := hg
  mem s hs _ := (hK₀ _).2 (Or.inl ⟨s, hs, rfl⟩)
  exists_mem s hs hx := ((hK₀ s).1 hs).resolve_right fun ⟨t, _, ht⟩ => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (ht.symm.subset hx)
    exact hne x y hy.symm
  orientation a b c hw := by
    refine ⟨fun hp => ?_, fun hp => ⟨hmap a b c hp, (hK₀ _).2 (Or.inl
      ⟨_, (hA.triangle _ _ _ hp).2.2.2, by simp⟩)⟩⟩
    obtain ⟨hp, hf⟩ := hp
    refine (orientation_iff_of_map hC hA hmap ?_).1 hp
    rcases (hK₀ _).1 hf with ⟨t, ht, he⟩ | ⟨t, -, he⟩
    · rwa [Finset.image_injective hg (he.trans (show ({![g a, g b, g c] 0, ![g a, g b, g c] 1,
        ![g a, g b, g c] 2} : Finset (Fin n)) = ({a, b, c} : Finset (Fin nA)).image g by simp))]
        at ht
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.symm.subset
        (show g x ∈ _ by rcases hw with rfl | rfl | rfl <;> simp))
      exact absurd hy.symm (hne x y)

/-- **The glued complex is banded.** -/
theorem exists_isBanded (hE : ∀ s ∈ E.faces, s.card ≤ 2) (hC : IsCoherent K P)
    (hA : IsCoherent KA PA) (hR : IsCoherent KR PR) {gA : Fin nA → Fin n} {gR : Fin nR → Fin n}
    (hgA : StrictMono gA) (hgR : StrictMono gR) (hlt : ∀ x y, gR x < gA y)
    (hcov : ∀ v, v ∈ Set.range gA ∨ v ∈ Set.range gR) {ιA : Fin E.numVertices → Fin nA}
    {ιR : Fin E.numVertices → Fin nR} (hιA : StrictMono ιA)
    (hedgeA : ∀ s ∈ E.faces, s.image ιA ∈ KA.faces) (hrim : IsRim KR PR E ιR)
    (hmemA : ∀ s ∈ KA.faces, s.image gA ∈ K.faces) (hmemR : ∀ s ∈ KR.faces, s.image gR ∈ K.faces)
    (hband : ∀ s ∈ E.prismFaces, s.image (Fin.addCases (gA ∘ ιA) (gR ∘ ιR)) ∈ K.faces)
    (hcases : ∀ s ∈ K.faces, (∃ t ∈ KA.faces, t.image gA = s) ∨
      (∃ t ∈ KR.faces, t.image gR = s) ∨
        ∃ t ∈ E.prismFaces, t.image (Fin.addCases (gA ∘ ιA) (gR ∘ ιR)) = s)
    (hmapA : ∀ a b c, ![a, b, c] ∈ PA → ![gA a, gA b, gA c] ∈ P)
    (hmapR : ∀ a b c, ![a, b, c] ∈ PR → ![gR a, gR b, gR c] ∈ P)
    (hfree : ∀ d : K.Dart, IsFree P d → ∀ u, d.1.1 ≠ gA (ιA u) ∧ d.1.1 ≠ gR (ιR u))
    (col : Fin E.numVertices → J) (hadj : ∀ u w, {u, w} ∈ E.faces → col u = col w)
    (hconn : ∀ u w, col u = col w → ReflTransGen (fun a b => {a, b} ∈ E.faces) u w) :
    ∃ nxt : Equiv.Perm (Fin E.numVertices),
      (∀ u, ∃ d : KR.Dart, IsFree PR d ∧ d.1 = (ιR u, ιR (nxt u))) ∧
      IsBanded K P (imageUnion KA KR gA gR)
        (partOrientation P (imageUnion KA KR gA gR)) (gA ∘ ιA) (gR ∘ ιR) col nxt := by
  classical
  obtain ⟨nxt, hnf, hne, hedge⟩ := hrim.exists_successor hR
  set K₀ := imageUnion KA KR gA gR with hK₀def
  have hK₀ : ∀ s, s ∈ K₀.faces ↔ (∃ t ∈ KA.faces, t.image gA = s) ∨
      ∃ t ∈ KR.faces, t.image gR = s := fun s => Iff.rfl
  have hAR : ∀ x y, gA x ≠ gR y := fun x y => (hlt y x).ne'
  set band : Fin (E.numVertices + E.numVertices) → Fin n := Fin.addCases (gA ∘ ιA) (gR ∘ ιR)
    with hbanddef
  have hbot : ∀ u, band (Fin.castAdd _ u) = gA (ιA u) := fun u => Fin.addCases_left u
  have htop : ∀ u, band (Fin.natAdd _ u) = gR (ιR u) := fun u => Fin.addCases_right u
  have hcol : ∀ u, col (nxt u) = col u := fun u => (hadj _ _ (hne u).2).symm
  refine ⟨nxt, hnf, {
    coherent := hC
    coherent₀ := ?_
    le := fun s hs => ?_
    orientation := fun a b c hp => hp.1
    strictMono := ?_
    apart := fun s hs u w hu hw => ?_
    split := fun s hs => ?_
    col_nxt := hcol
    connected := fun u w huw => ?_
    free_next := fun u => ?_
    edge := fun u => ?_
    square := fun u => ⟨?_, ?_⟩
    square_cases := fun a b c hab hac hbc hf hno => ?_
    free_off := hfree }⟩
  · refine IsCoherent.of_starMaps (fun a b c hp => hp.2) fun v => ?_
    rcases hcov v with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨nA, KA, PA, gA, x, hA, isStarMap_part hgA.injective hAR hC hA hmapA hK₀ x, rfl⟩
    · exact ⟨nR, KR, PR, gR, x, hR, isStarMap_part hgR.injective (fun x y => (hAR y x).symm) hC hR
        hmapR (fun s => (hK₀ s).trans or_comm) x, rfl⟩
  · rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [hmemA t ht, hmemR t ht]
  · intro x y hxy
    induction x using Fin.addCases with
    | left u =>
      induction y using Fin.addCases with
      | left w => simp only [Fin.addCases_left]; exact hgR (hrim.strictMono
          ((Fin.strictMono_castAdd _).lt_iff_lt.1 hxy))
      | right w => simp only [Fin.addCases_left, Fin.addCases_right]; exact hlt _ _
    | right u =>
      induction y using Fin.addCases with
      | left w =>
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        omega
      | right w => simp only [Fin.addCases_right]; exact hgA (hιA
          ((Fin.strictMono_natAdd _).lt_iff_lt.1 hxy))
  · rcases hs with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hw
      exact hAR _ _ hy
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hu
      exact hAR _ _ hy.symm
  · rcases hcases s hs with h₁ | h₁ | ⟨t, ht, rfl⟩
    · exact Or.inl (Or.inl h₁)
    · exact Or.inl (Or.inr h₁)
    refine Or.inr ?_
    obtain ⟨v, hv⟩ := Finset.image_nonempty.1 (E.nonempty_of_mem _ ht.1)
    refine ⟨col (prismProj _ v), fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have hcw : col (prismProj _ w) = col (prismProj _ v) := hadj _ _ (E.down_closed _ ht.1 _
      (Finset.insert_subset (Finset.mem_image_of_mem _ hw)
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hv)))
      (Finset.insert_nonempty _ _))
    induction w using Fin.addCases with
    | left z => exact ⟨z, by rwa [prismProj_castAdd] at hcw, Or.inl (hbot z)⟩
    | right z => exact ⟨z, by rwa [prismProj_natAdd] at hcw, Or.inr (htop z)⟩
  · have hcyc : ∀ a b, ReflTransGen (fun a b => {a, b} ∈ E.faces) a b → nxt.SameCycle a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl _ _
      | @tail y z _ hyz ih =>
        refine ih.trans ?_
        by_cases he : y = z
        · exact he ▸ .refl _ _
        rcases hedge y z he hyz with hz | hz
        · exact hz ▸ ⟨1, by simp⟩
        · exact hz ▸ Equiv.Perm.SameCycle.symm (⟨1, by simp⟩ : nxt.SameCycle z (nxt z))
    obtain ⟨i, hi⟩ := (hcyc u w (hconn u w huw)).exists_nat_pow_eq
    exact ⟨i, by rw [← hi, Equiv.Perm.coe_pow]⟩
  · obtain ⟨d, hd, hd₁⟩ := hnf u
    have hf : ({gR d.1.1, gR d.1.2} : Finset (Fin n)) ∈ K₀.faces :=
      Or.inr ⟨_, d.2.2, by simp⟩
    refine ⟨⟨(gR d.1.1, gR d.1.2), fun e => d.2.1 (hgR.injective e), hf⟩, fun c hc => ?_,
      Prod.ext (congrArg gR (congrArg Prod.fst hd₁)) (congrArg gR (congrArg Prod.snd hd₁))⟩
    rcases hc.2 with ⟨t, -, he⟩ | ⟨t, ht, he⟩
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.symm.subset
        (show gR d.1.1 ∈ _ by simp))
      exact hAR _ _ hy
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he.symm.subset (show c ∈ _ by simp))
      obtain rfl := hz
      have ht' : t = {d.1.1, d.1.2, z} := Finset.image_injective hgR.injective
        (he.trans (by simp))
      exact hd z ((orientation_iff_of_map hC hR hmapR (ht' ▸ ht)).1 hc.1)
  · have hf : ({nxt u, u} : Finset _) ∈ E.faces := Finset.pair_comm u (nxt u) ▸ (hne u).2
    exact Or.inl ⟨_, hedgeA _ hf, by simp⟩
  · have hs : ({Fin.castAdd _ (min u (nxt u)), Fin.natAdd _ u, Fin.natAdd _ (nxt u)} :
        Finset (Fin (E.numVertices + E.numVertices))) ∈ E.prismFaces := by
      refine ⟨?_, fun a b ha hb => ?_⟩
      · rw [show ({Fin.castAdd _ (min u (nxt u)), Fin.natAdd _ u, Fin.natAdd _ (nxt u)} :
            Finset (Fin (E.numVertices + E.numVertices))).image (prismProj _) = {u, nxt u} by
          simp only [Finset.image_insert, Finset.image_singleton, prismProj_castAdd,
            prismProj_natAdd]
          rcases min_choice u (nxt u) with e | e <;> rw [e] <;> ext <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto]
        exact (hne u).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj, Fin.natAdd_inj,
          castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, false_or, or_false] at ha hb
        subst hb
        rcases ha with rfl | rfl
        exacts [min_le_left _ _, min_le_right _ _]
    have := hband _ hs
    simp only [Finset.image_insert, Finset.image_singleton, hbot, htop] at this
    convert this using 1
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    tauto
  · have hs : ({Fin.castAdd _ (nxt u), Fin.castAdd _ u, Fin.natAdd _ (max u (nxt u))} :
        Finset (Fin (E.numVertices + E.numVertices))) ∈ E.prismFaces := by
      refine ⟨?_, fun a b ha hb => ?_⟩
      · rw [show ({Fin.castAdd _ (nxt u), Fin.castAdd _ u, Fin.natAdd _ (max u (nxt u))} :
            Finset (Fin (E.numVertices + E.numVertices))).image (prismProj _) = {u, nxt u} by
          simp only [Finset.image_insert, Finset.image_singleton, prismProj_castAdd,
            prismProj_natAdd]
          rcases max_choice u (nxt u) with e | e <;> rw [e] <;> ext <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto]
        exact (hne u).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj, Fin.natAdd_inj,
          castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, false_or, or_false] at ha hb
        subst ha
        rcases hb with rfl | rfl
        exacts [le_max_right _ _, le_max_left _ _]
    have := hband _ hs
    simpa only [Finset.image_insert, Finset.image_singleton, hbot, htop, Function.comp_apply]
      using this
  · rcases hcases _ hf with h₁ | h₁ | ⟨t, ht, he⟩
    · exact absurd (Or.inl h₁) hno
    · exact absurd (Or.inr h₁) hno
    -- a triangle of the prism lies over an edge, with two vertices at one height
    have hbinj : Function.Injective band := fun x y hxy => by
      induction x using Fin.addCases with
      | left p =>
        induction y using Fin.addCases with
        | left q =>
          rw [hbot, hbot] at hxy
          exact congrArg _ (hιA.injective (hgA.injective hxy))
        | right q => rw [hbot, htop] at hxy; exact absurd hxy (hAR _ _)
      | right p =>
        induction y using Fin.addCases with
        | left q => rw [hbot, htop] at hxy; exact absurd hxy.symm (hAR _ _)
        | right q =>
          rw [htop, htop] at hxy
          exact congrArg _ (hrim.strictMono.injective (hgR.injective hxy))
    have h3 : t.card = 3 := by
      rw [← Finset.card_image_of_injective t hbinj, he]
      exact Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hp2 := hE _ ht.1
    obtain ⟨p, q, hpq, hproj⟩ : ∃ p q, p < q ∧ t.image (prismProj _) = {p, q} := by
      have h12 : (t.image (prismProj E.numVertices)).card = 1 ∨
          (t.image (prismProj E.numVertices)).card = 2 := by
        have := (E.nonempty_of_mem _ ht.1).card_pos
        omega
      rcases h12 with h1 | h2
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
        have hsub : t ⊆ {Fin.castAdd _ p, Fin.natAdd _ p} := fun x hx => by
          have := hp.subset (Finset.mem_image_of_mem _ hx)
          rw [Finset.mem_singleton] at this
          induction x using Fin.addCases with
          | left z =>
            rw [prismProj_castAdd] at this
            exact this ▸ Finset.mem_insert_self _ _
          | right z =>
            rw [prismProj_natAdd] at this
            exact this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      · obtain ⟨p, q, hne', hpq'⟩ := Finset.card_eq_two.1 h2
        rcases lt_or_gt_of_ne hne' with h | h
        exacts [⟨p, q, h, hpq'⟩, ⟨q, p, h, hpq'.trans (Finset.pair_comm p q)⟩]
    have hsub : ∀ x ∈ t, x = Fin.castAdd _ p ∨ x = Fin.castAdd _ q ∨
        x = Fin.natAdd _ p ∨ x = Fin.natAdd _ q := fun x hx => by
      have := hproj.subset (Finset.mem_image_of_mem _ hx)
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      induction x using Fin.addCases with
      | left z =>
        rw [prismProj_castAdd] at this
        exact this.elim (fun e => Or.inl (congrArg _ e)) fun e => Or.inr (Or.inl (congrArg _ e))
      | right z =>
        rw [prismProj_natAdd] at this
        exact this.elim (fun e => Or.inr (Or.inr (Or.inl (congrArg _ e))))
          fun e => Or.inr (Or.inr (Or.inr (congrArg _ e)))
    have hstair : t = {Fin.castAdd _ p, Fin.castAdd _ q, Fin.natAdd _ q} ∨
        t = {Fin.castAdd _ p, Fin.natAdd _ p, Fin.natAdd _ q} := by
      by_cases hnp : Fin.natAdd _ p ∈ t
      · refine Or.inr (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
          (Finset.card_le_three.trans h3.ge))
        rcases hsub x hx with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd (ht.2 p q hnp hx) (not_le.2 hpq)
          | simp
      · refine Or.inl (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
          (Finset.card_le_three.trans h3.ge))
        rcases hsub x hx with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd hx hnp
          | simp
    have hedge' := hedge p q hpq.ne (hproj ▸ ht.1)
    rcases hstair with rfl | rfl <;>
      simp only [Finset.image_insert, Finset.image_singleton, hbot, htop] at he <;>
      rcases hedge' with hx | hx
    · refine ⟨p, Or.inr ?_⟩
      rw [← he, hx, max_eq_right hpq.le]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]; tauto
    · refine ⟨q, Or.inr ?_⟩
      rw [← he, hx, max_eq_left hpq.le]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    · refine ⟨p, Or.inl ?_⟩
      rw [← he, hx, min_eq_left hpq.le]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]; tauto
    · refine ⟨q, Or.inl ?_⟩
      rw [← he, hx, min_eq_right hpq.le]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]; tauto

end TuraevViro.Surfaces
