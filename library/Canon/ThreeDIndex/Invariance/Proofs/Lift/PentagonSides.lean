/-
The sides of the lifted tetrahedra on the two ways around a pentagon.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Sequences
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Filled
import Canon.ThreeDIndex.Invariance.Proofs.Lift.TwoThree

/-!
# The sides around a pentagon

In a layering a new triangle of two members only is the one along which they are glued.  Two
lifted tetrahedra agree on their sides when the sides with a common triangle have one orientation
there; this passes to neighbours with the same vertices, and around a pentagon it fixes all five
orientations from one of them.

## Main definitions

* `SpineCalculus.Development.AgreeOnSides`

## Main results

* `SpineCalculus.PolygonFlips.IsLaid.fst_nb_eq_of_pair`: the inner gluings.
* `SpineCalculus.Development.exists_orders`: the orders of the five tetrahedra.
-/

noncomputable section

open Finset Function Equiv TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open SpineCalculus.PolygonFlips
open scoped OnePoint

namespace SpineCalculus

namespace PolygonFlips

variable {Λ ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4}
  {F : Finset ι} {B : Set Λ} {X Y : Set (Λ × Fin 4)}

/-- **Two members that alone have a triangle, new to the layering, are glued along it.** -/
theorem IsLaid.fst_nb_eq_of_pair {l : List Λ} (hP : IsPairing vert nb)
    (hl : IsLaid vert nb F X l Y) {e : ℕ → ι} {n : ℕ} (he : Set.InjOn e (Set.Iic n))
    {t : PolygonTree} {o : ℕ} (ht : o + t.leaves ≤ n) (hX : IsFront vert nb F B X (t.tris e o))
    {L M : Λ} (hL : L ∈ l) (hM : M ∈ l) (hne : L ≠ M) {b : Fin 4}
    (hsub : sideVerts vert (L, b) ⊆ tetVerts vert M) (hno : sideVerts vert (L, b) ∉ t.tris e o)
    (hpair : ∀ N ∈ l, sideVerts vert (L, b) ⊆ tetVerts vert N → N = L ∨ N = M) :
    (nb (L, b)).1 = M := by
  obtain ⟨d, hd⟩ := (mem_powersetCard_tetVerts (hP.injective M)).1
    (mem_powersetCard.2 ⟨hsub, card_sideVerts (s := (L, b)) (hP.injective L)⟩)
  induction hl generalizing B t with
  | nil => simp at hL
  | @cons X Y N l a a' hs hs' haa hLF hrest ih =>
    obtain ⟨hNB, hnew, hfl, hY⟩ := hX.step hP haa hs hs' hLF fun s hs u hu hne hc => by
      obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht hs hu hne hc
      exact htt ▸ hr.isFlip he ht
    obtain ⟨t', hr, htt⟩ := exists_rot_of_isFlip he ht hfl
    rw [← htt] at hY
    have ht' : o + t'.leaves ≤ n := hr.leaves_eq ▸ ht
    obtain ⟨hnd, hnB, -⟩ := hrest.exists_front hP he ht' hY
    have hNl : N ∉ l := fun h => hnB N h (.inl rfl)
    have hother : ∀ c, sideVerts vert (N, c) = sideVerts vert (L, b) →
        (N, c) ∈ nextSides nb X N a a' := fun c hc => by
      refine .inr ⟨rfl, ?_, ?_⟩ <;> rintro (rfl : c = _)
      exacts [hno (hc ▸ hX.mem_of_nb_mem hP hs), hno (hc ▸ hX.mem_of_nb_mem hP hs')]
    have hglue : ∀ c, sideVerts vert (N, c) = sideVerts vert (L, b) → ∀ K ∈ l, ∀ c',
        sideVerts vert (K, c') = sideVerts vert (L, b) → (∀ K' ∈ l,
          sideVerts vert (L, b) ⊆ tetVerts vert K' → K' = K) → nb (K, c') = (N, c) := by
      intro c hc K hK c' hc' huniq
      have honce : TouchesOnce vert l (sideVerts vert (K, c')) := fun P hP' Q hQ hPs hQs =>
        (huniq P hP' (hc' ▸ hPs)).trans (huniq Q hQ (hc' ▸ hQs)).symm
      have hmem : sideVerts vert (K, c') ∈ t'.tris e o := by
        rw [hc', ← hc, ← mem_coe, ← hY.image_eq]
        exact Set.mem_image_of_mem _ (hother c hc)
      refine hY.injOn ((hrest.of_touchesOnce hP he ht' hY hK honce).1 hmem) (hother c hc) ?_
      rw [hP.verts_nb, hc', hc]
    obtain rfl | hL' := List.mem_cons.1 hL
    · have hM' : M ∈ l := (List.mem_cons.1 hM).resolve_left fun e => hne e.symm
      have := hglue b rfl M hM' d hd fun K hK hKs =>
        (hpair K (List.mem_cons_of_mem _ hK) hKs).resolve_left fun e => hNl (e ▸ hK)
      rw [← this, hP.nb_nb]
    obtain rfl | hM' := List.mem_cons.1 hM
    · rw [hglue d hd L hL' b rfl fun K hK hKs =>
        (hpair K (List.mem_cons_of_mem _ hK) hKs).resolve_right fun e => hNl (e ▸ hK)]
    · refine ih ht' hY hL' hM' (fun h => ?_) fun K hK => hpair K (List.mem_cons_of_mem _ hK)
      rw [htt, flipAcross, mem_union, mem_sdiff, mem_sdiff] at h
      obtain ⟨h, -⟩ | ⟨h, -⟩ := h
      · exact hno h
      · obtain e' | e' := hpair N List.mem_cons_self (mem_powersetCard.1 h).1
        exacts [hNl (e' ▸ hL'), hNl (e' ▸ hM')]

/-- Among five points of a pentagon a triangle of two members of one way is not in the first
triangulation. -/
theorem notMem_fan_union {a b c d e : ι} (hn : [a, b, c, d, e].Nodup) {X₀ : Triangles ι}
    (hX₀ : Disjoint X₀ (fan a b c d e ∪ fan d e a b c ∪ fan b c d e a ∪ fan c d e a b ∪
      fan e a b c d))
    {Q Q' T : Finset ι}
    (hQ : [Q, Q'].Sublist [({a, b, c, d} : Finset ι), {a, b, d, e}] ∨
      [Q, Q'].Sublist [({a, c, d, e} : Finset ι), {a, b, c, e}, {b, c, d, e}])
    (hT : #(T) = 3) (hTQ : T ⊆ Q) (hTQ' : T ⊆ Q') : T ∉ fan a b c d e ∪ X₀ := by
  have hf := injective_fivePoints hn
  set f := ![a, b, c, d, e]
  have himg : ∀ i j k l : Fin 5, ({f i, f j, f k, f l} : Finset ι) =
      ({i, j, k, l} : Finset (Fin 5)).image f := fun i j k l => by simp [image_insert]
  have hfan : ∀ i j k l m : Fin 5, fan (f i) (f j) (f k) (f l) (f m) =
      (fan i j k l m).image (Finset.image f) := fun i j k l m => by simp [fan, image_insert]
  obtain ⟨i, j, hij, rfl, rfl⟩ : ∃ i j : Finset (Fin 5), ([i, j].Sublist
      [({0, 1, 2, 3} : Finset (Fin 5)), {0, 1, 3, 4}] ∨ [i, j].Sublist
        [({0, 2, 3, 4} : Finset (Fin 5)), {0, 1, 2, 4}, {1, 2, 3, 4}]) ∧
      i.image f = Q ∧ j.image f = Q' := by
    have key : ∀ {m : List (Finset (Fin 5))}, [Q, Q'].Sublist (m.map (Finset.image f)) →
        ∃ i j, [i, j].Sublist m ∧ i.image f = Q ∧ j.image f = Q' := fun {m} h => by
      obtain ⟨m', hm', e'⟩ := List.sublist_map_iff.1 h
      obtain ⟨i, _, rfl, rfl, e''⟩ := List.map_eq_cons_iff.1 e'.symm
      obtain ⟨j, _, rfl, rfl, e'''⟩ := List.map_eq_cons_iff.1 e''
      rw [List.map_eq_nil_iff.1 e'''] at hm'
      exact ⟨i, j, hm', rfl, rfl⟩
    obtain h | h := hQ
    · obtain ⟨i, j, hm, hi⟩ := key (m := [{0, 1, 2, 3}, {0, 1, 3, 4}])
        (by simp only [List.map_cons, List.map_nil, ← himg]; exact h)
      exact ⟨i, j, .inl hm, hi⟩
    · obtain ⟨i, j, hm, hi⟩ := key (m := [{0, 2, 3, 4}, {0, 1, 2, 4}, {1, 2, 3, 4}])
        (by simp only [List.map_cons, List.map_nil, ← himg]; exact h)
      exact ⟨i, j, .inr hm, hi⟩
  obtain ⟨T, hTi, rfl⟩ := subset_image_iff.1 hTQ
  rw [image_subset_image_iff hf] at hTQ'
  rw [card_image_of_injective _ hf] at hT
  have key : ∀ T : Finset (Fin 5), #(T) = 3 → ∀ l ∈
      [({0, 1, 2, 3} : Finset (Fin 5)), {0, 1, 3, 4}].sublists ++
        [({0, 2, 3, 4} : Finset (Fin 5)), {0, 1, 2, 4}, {1, 2, 3, 4}].sublists,
      l.length = 2 → (∀ Q ∈ l, T ⊆ Q) → T ∉ fan 0 1 2 3 4 ∧ T ∈ fan 0 1 2 3 4 ∪ fan 3 4 0 1 2 ∪
        fan 1 2 3 4 0 ∪ fan 2 3 4 0 1 ∪ fan 4 0 1 2 3 := by
    decide +kernel
  obtain ⟨hno, hin⟩ := key T hT [i, j]
    (List.mem_append.2 (hij.imp List.mem_sublists.2 List.mem_sublists.2)) rfl (by
      simp [hTi, hTQ'])
  have hmem := mem_image_of_mem (Finset.image f) hin
  simp only [image_union, ← hfan] at hmem
  rw [mem_union, show fan a b c d e = (fan 0 1 2 3 4).image (Finset.image f) from hfan 0 1 2 3 4,
    (Finset.image_injective hf).mem_finset_image]
  exact fun h => h.elim hno fun h => disjoint_left.1 hX₀ h hmem

end PolygonFlips

namespace Development

variable {M : Type*} [TopologicalSpace M] {T T' : GluedTetrahedra M} {G P : Type*} [Group G]
  [MulAction G P] [DecidableEq P] {D : Development T G P} {D' : Development T' G P}

/-- The vertices of a translate are the translates of the vertices. -/
theorem tetVerts_mul (γ : G) (L : G × T.Tet) :
    tetVerts D.liftVert (γ * L.1, L.2) = (tetVerts D.liftVert L).image (γ • ·) := by
  simp only [tetVerts, image_image]
  exact image_congr fun a _ => D.liftVert_mul γ L a

/-- Sides with a common triangle have one orientation there. -/
def AgreeOnSides (D : Development T G P) (D' : Development T' G P) (L : G × T.Tet)
    (L' : G × T'.Tet) : Prop :=
  ∀ b b', sideVerts D.liftVert (L, b) = sideVerts D'.liftVert (L', b') →
    SameSide D D' (L, b) (L', b')

/-- Translates of tetrahedra that agree on their sides agree. -/
theorem AgreeOnSides.mul (γ : G) {L : G × T.Tet} {L' : G × T'.Tet}
    (h : AgreeOnSides D D' L L') : AgreeOnSides D D' (γ * L.1, L.2) (γ * L'.1, L'.2) :=
  fun i j he => (h i j (Finset.image_injective (MulAction.injective γ)
    (by rwa [sideVerts_mul, sideVerts_mul] at he))).mul γ

variable (hinj : ∀ L, Injective (D.liftVert L)) (hinj' : ∀ L, Injective (D'.liftVert L))
include hinj hinj'

omit hinj in
/-- Two tetrahedra with the same vertices agree on their sides when the renumbering is even. -/
theorem agreeOnSides_of_even {L : G × T.Tet} {L' : G × T'.Tet} {σ : Perm (Fin 4)}
    (hσ : ∀ a, D'.liftVert L' (σ a) = D.liftVert L a) (hs : Perm.sign σ = 1) :
    AgreeOnSides D D' L L' := fun b b' he => by
  refine ⟨σ, hs, ?_, fun a _ => hσ a⟩
  show σ b = b'
  exact sideVerts_injective (hinj' L')
    ((sideVerts_eq_of_perm σ rfl fun a _ => hσ a).symm.trans he)

omit hinj in
/-- **Agreement on the sides passes to neighbours with the same vertices**, where it is evenness
of the renumbering. -/
theorem AgreeOnSides.nb (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    {s : (G × T.Tet) × Fin 4} {s' : (G × T'.Tet) × Fin 4}
    (h : AgreeOnSides D D' s.1 s'.1) (he : sideVerts D.liftVert s = sideVerts D'.liftVert s')
    (hv : tetVerts D.liftVert (D.liftNb s).1 = tetVerts D'.liftVert (D'.liftNb s').1) :
    AgreeOnSides D D' (D.liftNb s).1 (D'.liftNb s').1 := by
  obtain ⟨ρ, hρ, hb, hρv⟩ := (h s.2 s'.2 he).nb hT hT'
  refine agreeOnSides_of_even hinj' (σ := ρ) (fun a => ?_) hρ
  by_cases ha : a = (D.liftNb s).2
  swap
  · exact hρv a ha
  subst ha
  have hmem : D'.liftVert (D'.liftNb s').1 (ρ (D.liftNb s).2) ∈
      tetVerts D.liftVert (D.liftNb s).1 := hv ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨x, -, hx⟩ := mem_image.1 hmem
  by_cases hxa : x = (D.liftNb s).2
  · rw [← hx, hxa]
  · exact absurd (ρ.injective (hinj' _ (hx ▸ hρv x hxa :))) hxa

omit hinj in
/-- Agreement on the sides of tetrahedra with the same vertices is evenness. -/
theorem AgreeOnSides.sign_eq_one {L : G × T.Tet} {L' : G × T'.Tet} (h : AgreeOnSides D D' L L')
    {σ : Perm (Fin 4)} (hσ : ∀ a, D'.liftVert L' (σ a) = D.liftVert L a) : Perm.sign σ = 1 := by
  obtain ⟨ρ, hρ, -, hv⟩ := h 0 (σ 0) (sideVerts_eq_of_perm σ rfl fun a _ => hσ a)
  rw [← hρ]
  exact congrArg _ (perm_eq_of_forall_ne fun a ha => hinj' L' ((hσ a).trans (hv a ha).symm))

/-- Positive tetrahedra with the same vertices agree on their sides. -/
theorem agreeOnSides_of_isPositiveTetrahedron (f : P → OnePoint ℂ) {L : G × T.Tet}
    {L' : G × T'.Tet} (hv : tetVerts D.liftVert L = tetVerts D'.liftVert L')
    (h : IsPositiveTetrahedron (f ∘ D.liftVert L))
    (h' : IsPositiveTetrahedron (f ∘ D'.liftVert L')) : AgreeOnSides D D' L L' := by
  have hmem : ∀ a, ∃ c, D'.liftVert L' c = D.liftVert L a := fun a => by
    obtain ⟨c, -, hc⟩ := mem_image.1 (hv ▸ mem_image_of_mem _ (mem_univ a) :
      D.liftVert L a ∈ tetVerts D'.liftVert L')
    exact ⟨c, hc⟩
  choose σ hσ using hmem
  let σ' : Perm (Fin 4) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1
    fun a b e => hinj L (by rw [← hσ, e, hσ]))
  refine agreeOnSides_of_even hinj' (σ := σ') hσ (sign_eq_one_of_isPositiveTetrahedron h' ?_)
  rwa [show (f ∘ D'.liftVert L') ∘ σ' = f ∘ D.liftVert L from funext fun a => congrArg f (hσ a)]

variable {p : Fin 5 → P} (hp : Injective p) {old : Fin 2 → G × T.Tet} {new : Fin 3 → G × T'.Tet}
  (hold : ∀ j, tetVerts D.liftVert (old j) = univ.image (p ∘ (missedOld j).succAbove))
  (hnew : ∀ k, tetVerts D'.liftVert (new k) = univ.image (p ∘ (missedNew k).succAbove))

include hp hold hnew

/-- **The orders of the five tetrahedra.** If the first is named positively and agrees with one of
the other three on their sides, the orders are those of a 2–3 move and all pairs agree. -/
theorem exists_orders (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (hglue : ∀ b, D.liftVert (old 0) b = p 0 → (D.liftNb (old 0, b)).1 = old 1)
    (hglue' : ∀ k l, k ≠ l → ∀ b, D'.liftVert (new k) b = p (missedNew l) →
      (D'.liftNb (new k, b)).1 = new l)
    (O₀ : Perm (Fin 4)) (hO₀ : ∀ a, D.liftVert (old 0) a = p ((missedOld 0).succAbove (O₀ a)))
    (hs₀ : Perm.sign O₀ = 1) (k₀ : Fin 3)
    (hseed : ∀ b b', D.liftVert (old 0) b = p (missedNew k₀) →
      D'.liftVert (new k₀) b' = p (missedOld 0) → SameSide D D' (old 0, b) (new k₀, b')) :
    (∀ j, ∃ O : Perm (Fin 4), Perm.sign O = 1 ∧
        ∀ a, D.liftVert (old j) a = p ((missedOld j).succAbove (O a))) ∧
      (∀ k, ∃ O : Perm (Fin 4), Perm.sign O = (if k = 1 then -1 else 1) ∧
        ∀ a, D'.liftVert (new k) a = p ((missedNew k).succAbove (O a))) ∧
      ∀ j k, AgreeOnSides D D' (old j) (new k) := by
  choose O hO using fun j => exists_order (hinj (old j)) (hold j)
  choose O' hO' using fun k => exists_order (hinj' (new k)) (hnew k)
  have hne : ∀ j k, missedOld j ≠ missedNew k := by decide
  have hsurj : ∀ (m : Fin 5) (Q : Perm (Fin 4)) m', m' ≠ m → ∃ b, m.succAbove (Q b) = m' :=
    fun m Q m' h => by
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq h
      exact ⟨Q.symm x, by simp⟩
  have e₀ : Perm.sign (O 0) = 1 := by
    rw [← hs₀]
    exact congrArg _ (Equiv.ext fun a =>
      (missedOld 0).succAbove_right_injective (hp ((hO 0 a).symm.trans (hO₀ a))))
  have e₁ : Perm.sign (O 1) = 1 := by
    obtain ⟨b, hb⟩ := hsurj (missedOld 0) (O 0) (missedOld 1) (by decide)
    have hn := hglue b (by rw [hO 0 b, hb]; rfl)
    rw [sign_of_glued hp hT (hO 0) (fun a => by rw [hn]; exact hO 1 a)
      (show missedOld 0 ≠ missedOld 1 by decide) hb, e₀]
    decide
  have hstep : ∀ k l, k ≠ l →
      Perm.sign (O' l) = -(transitionSign (missedNew k) (missedNew l) * Perm.sign (O' k)) := by
    intro k l hkl
    have hm : missedNew l ≠ missedNew k := by revert k l; decide
    obtain ⟨b, hb⟩ := hsurj (missedNew k) (O' k) (missedNew l) hm
    have hn := hglue' k l hkl b (by rw [hO' k b, hb])
    exact sign_of_glued hp hT' (hO' k) (fun a => by rw [hn]; exact hO' l a) hm.symm hb
  have ek₀ : Perm.sign (O' k₀) = transitionSign (missedOld 0) (missedNew k₀) := by
    obtain ⟨b, hb⟩ := hsurj (missedOld 0) (O 0) (missedNew k₀) (hne 0 k₀).symm
    obtain ⟨b', hb'⟩ := hsurj (missedNew k₀) (O' k₀) (missedOld 0) (hne 0 k₀)
    have := (sameSide_iff_sign hp (hO 0) (hO' k₀) (hne 0 k₀) hb hb').1
      (hseed b b' (by rw [hO 0 b, hb]) (by rw [hO' k₀ b', hb']))
    rwa [e₀, mul_one] at this
  have eN : ∀ k, Perm.sign (O' k) = if k = 1 then -1 else 1 := by
    intro k
    have table : ∀ k : Fin 3, transitionSign (missedOld 0) (missedNew k) =
        if k = 1 then -1 else 1 := by decide
    have table' : ∀ k l : Fin 3, k ≠ l → -(transitionSign (missedNew k) (missedNew l) *
        if k = 1 then -1 else 1) = if l = 1 then -1 else 1 := by decide
    by_cases hk : k₀ = k
    · rw [← hk, ek₀, table]
    · rw [hstep k₀ k hk, ek₀, table, table' _ _ hk]
  have eO : ∀ j, Perm.sign (O j) = 1 := Fin.forall_fin_two.2 ⟨e₀, e₁⟩
  refine ⟨fun j => ⟨O j, eO j, hO j⟩, fun k => ⟨O' k, eN k, hO' k⟩, fun j k b b' he => ?_⟩
  have hb : D.liftVert (old j) b = p (missedNew k) ∧
      D'.liftVert (new k) b' = p (missedOld j) := by
    rw [sideVerts_eq_erase (hinj _), sideVerts_eq_erase (hinj' _), hold, hnew] at he
    have hp' : ∀ m : Fin 5, univ.image (p ∘ m.succAbove) = (univ.erase m).image p := fun m => by
      rw [← image_image, Fin.image_succAbove_univ, compl_singleton]
    rw [hp', hp', hO, hO', ← image_erase hp, ← image_erase hp] at he
    have hset := Finset.image_injective hp he
    have key : ∀ m m' x y : Fin 5, m ≠ m' → m ≠ x → m' ≠ y →
        (univ.erase m).erase x = (univ.erase m').erase y → x = m' ∧ y = m := by decide +kernel
    obtain ⟨h1, h2⟩ := key _ _ _ _ (hne j k) (Fin.succAbove_ne _ _).symm
      (Fin.succAbove_ne _ _).symm hset
    exact ⟨by rw [hO, h1], by rw [hO', h2]⟩
  refine (sameSide_iff_sign hp (hO j) (hO' k) (hne j k)
    (hp ((hO j b).symm.trans hb.1)) (hp ((hO' k b').symm.trans hb.2))).2 ?_
  have table : ∀ j k, (if k = 1 then -1 else 1 : ℤˣ) =
      transitionSign (missedOld j) (missedNew k) := by decide
  rw [eO, eN, mul_one, table]

end Development

end SpineCalculus

end
