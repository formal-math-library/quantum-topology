import Canon.Lemmas.Combinatorics.NoncrossingMatching
import Canon.Skein.Spider.TemperleyLieb
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

open MvPolynomial Spider.CrossinglessMatching LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace TemperleyLiebSanity

/-- One strand. -/
abbrev s1 : FreeMonoid Unit := FreeMonoid.of ()
/-- Two strands. -/
abbrev s2 : FreeMonoid Unit := s1 * s1
/-- Five strands. -/
abbrev s5 : FreeMonoid Unit := s2 * s2 * s1

/-- The matching `0↔1, 2↔3` of four points. -/
def par4 : Spider.CrossinglessMatching 4 :=
  ⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔1, 2↔5, 3↔4` of six points (a basis web of `B₆`, Kuperberg §2). -/
def m6 : Spider.CrossinglessMatching 6 :=
  ⟨![1, 0, 5, 4, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- A web of `W(2,3,4,5)` whose strands all join different clasps, `1 ↔ 2` a U-turn across
clasps. -/
def w14 : Spider.CrossinglessMatching 14 :=
  ⟨![13, 2, 1, 12, 5, 4, 11, 10, 9, 8, 7, 6, 3, 0], by intro i; fin_cases i <;> rfl, by decide,
    by decide⟩

/-- `B₀` is the single empty matching.
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem card_zero : Nat.card (Spider.CrossinglessMatching 0) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ => Spider.CrossinglessMatching.ext (funext fun i => i.elim0)⟩, ⟨rainbow 0⟩⟩

/-- `B₃ = ∅`: an odd number of points has no matching.
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem isEmpty_three : IsEmpty (Spider.CrossinglessMatching 3) := ⟨fun m => by
  have key : ∀ a b c : Fin 3, ![a, b, c] 0 ≠ 0 → ![a, b, c] 1 ≠ 1 → ![a, b, c] 2 ≠ 2 →
      (∀ i, ![a, b, c] (![a, b, c] i) = i) → False := by decide
  have hm : m.partner = ![m.partner 0, m.partner 1, m.partner 2] := by
    funext i; fin_cases i <;> rfl
  exact key _ _ _ (hm ▸ m.ne_self 0) (hm ▸ m.ne_self 1) (hm ▸ m.ne_self 2)
    (hm ▸ m.involutive)⟩

/-- `|B₄| = 2` (the two crossingless matchings; there are three perfect matchings).
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem card_four : Nat.card (Spider.CrossinglessMatching 4) = 2 := by
  have key : ∀ a b c d : Fin 4, (∀ i, ![a, b, c, d] i ≠ i) →
      (∀ i, ![a, b, c, d] (![a, b, c, d] i) = i) →
      (∀ i j, ¬ (i < j ∧ j < ![a, b, c, d] i ∧ ![a, b, c, d] i < ![a, b, c, d] j)) →
      ![a, b, c, d] = ![1, 0, 3, 2] ∨ ![a, b, c, d] = ![3, 2, 1, 0] := by decide
  refine Nat.card_eq_two_iff.2 ⟨par4, rainbow 2, fun h => ?_, ?_⟩
  · have := congrArg (fun m : Spider.CrossinglessMatching 4 => m.partner 0) h; revert this
    decide
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have hm : m.partner = ![m.partner 0, m.partner 1, m.partner 2, m.partner 3] := by
      funext i; fin_cases i <;> rfl
    rcases key _ _ _ _ (hm ▸ m.ne_self) (hm ▸ m.involutive) (hm ▸ m.noncrossing) with h | h
    · exact Or.inl (Spider.CrossinglessMatching.ext (hm.trans h))
    · exact Or.inr (Spider.CrossinglessMatching.ext
        ((hm.trans h).trans (by funext i; fin_cases i <;> rfl)))

/-- The matching conditions on a permutation of six points: involutive, fixed-point-free, no two
chords interleaved. -/
def IsMatchingSix (f : Equiv.Perm (Fin 6)) : Prop :=
  (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧ (∀ i j, ¬ (i < j ∧ j < f i ∧ f i < f j))

instance : DecidablePred IsMatchingSix := fun _ => by unfold IsMatchingSix; infer_instance

/-- A crossingless matching of six points is a permutation (its partner map) satisfying the
matching conditions. -/
def crossinglessMatchingSixEquiv :
    Spider.CrossinglessMatching 6 ≃ {f : Equiv.Perm (Fin 6) // IsMatchingSix f} where
  toFun m := ⟨Function.Involutive.toPerm _ m.involutive, m.involutive, m.ne_self, m.noncrossing⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- `|B₆| = 5`, the Catalan number `C₃` (there are fifteen perfect matchings of six points).
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem card_six : Nat.card (Spider.CrossinglessMatching 6) = 5 := by
  rw [Nat.card_congr crossinglessMatchingSixEquiv, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

/-- Agreement with Khovanov's carrier (`Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat`): the
crossingless matchings of `2k` points here are exactly Khovanov's `CrossinglessMatching k`, by an
equivalence that keeps the partner of every point.
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem crossinglessMatching_agree (k : ℕ) :
    ∃ e : _root_.CrossinglessMatching k ≃ Spider.CrossinglessMatching (2 * k),
      ∀ m, (e m).partner = m.pair :=
  ⟨{ toFun := fun m => ⟨m.pair, m.involutive, m.pair_ne,
        fun i j h => m.noncrossing i j h.1 h.2.1 h.2.2⟩
     invFun := fun m => ⟨m.partner, m.involutive, m.ne_self,
        fun i j h₁ h₂ h₃ => m.noncrossing i j ⟨h₁, h₂, h₃⟩⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

section Spider

variable {R : Type*} [CommRing R]

/-- The join of two basis webs is the basis web of their juxtaposition. -/
theorem join_single (δ : R) (a b : FreeMonoid Unit) (m₁ : Spider.CrossinglessMatching a.length)
    (m₂ : Spider.CrossinglessMatching b.length) :
    (a1Spider R δ).join a b (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) =
      (Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1 :
        WebSpace R (a * b).length) := by
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- Transporting a basis web along an equality of strand words. -/
theorem spider_cast_single (δ : R) {s s' : FreeMonoid Unit}
    (h : ((a1Spider R δ).W s : Type _) = (a1Spider R δ).W s') (hs : s = s')
    (m : Spider.CrossinglessMatching s.length) :
    _root_.cast h (Finsupp.single m 1 : WebSpace R s.length) =
      (Finsupp.single (m.cast (congrArg _ hs)) 1 : WebSpace R s'.length) := by
  subst hs; rfl

/-- `castLin` on a basis web. -/
theorem castLin_single {n n' : ℕ} (hn : n = n') (m : Spider.CrossinglessMatching n) :
    castLin R hn (Finsupp.single m 1) = Finsupp.single (m.cast hn) 1 := by
  rw [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `rotateLin` on a basis web. -/
theorem rotateLin_single (n r : ℕ) (m : Spider.CrossinglessMatching n) :
    rotateLin R n r (Finsupp.single m 1) = Finsupp.single (rotate^[r] m) 1 := by
  rw [rotateLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `capFront` on a basis web: the capped web, times `δ` if the cap closes a loop. -/
theorem capFront_single (δ : R) (k : ℕ) (m : Spider.CrossinglessMatching (k + 2)) :
    capFront R δ k (Finsupp.single m 1) =
      (if m.partner 0 = 1 then δ else 1) • Finsupp.single m.capMatching 1 := by
  rw [capFront, Finsupp.linearCombination_single, one_smul]

/-- The spider rotation on a basis web. -/
theorem spider_rotate_single (δ : R) (a b : FreeMonoid Unit)
    (m : Spider.CrossinglessMatching (a * b).length) :
    (a1Spider R δ).rotate a b (Finsupp.single m 1) = (Finsupp.single ((rotate^[b.length] m).cast
      (by simp only [FreeMonoid.length_mul, add_comm])) 1 : WebSpace R (b * a).length) := by
  show castLin R _ (rotateLin R _ _ (Finsupp.single m 1)) = _
  rw [rotateLin_single, castLin_single]

/-- The spider stitch on a basis web. -/
theorem spider_stitch_single (δ : R) (a b : FreeMonoid Unit)
    (m : Spider.CrossinglessMatching (a * star a * b).length)
    (hn : (a * star a * b).length = a.length + a.length + b.length) :
    (a1Spider R δ).stitch a b (Finsupp.single m 1) = stitchLin R δ a.length b.length
      (Finsupp.single (m.cast hn) 1) := by
  show stitchLin R δ _ _ (castLin R _ (Finsupp.single m 1)) = _
  rw [castLin_single]

/-- Two transports compose. -/
theorem cast_cast' {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
    (m : Spider.CrossinglessMatching n) : (m.cast h).cast h' = m.cast (h.trans h') := by
  subst h h'; rfl

/-- The A1 spider composite (the Temperley–Lieb composite) of two basis webs `x ∈ B(ab)`,
`y ∈ B(b* c)`: juxtapose, rotate `|b b* c|` steps, stitch `|b|` strands, rotate `|a|` steps
back. -/
theorem compose_single (δ : R) {a b c : FreeMonoid Unit}
    (x : Spider.CrossinglessMatching (a * b).length)
    (y : Spider.CrossinglessMatching (star b * c).length)
    (h₀ : (a * b).length + (star b * c).length = (a * (b * star b * c)).length)
    (h₁ : (a * (b * star b * c)).length = b.length + b.length + (c * a).length)
    (h₂ : (c * a).length = (a * c).length)
    (h₃ : (b * star b * (c * a)).length = b.length + b.length + (c * a).length)
    (M : Spider.CrossinglessMatching (b.length + b.length + (c * a).length))
    (hM : (rotate^[(b * star b * c).length] ((x.join y).cast h₀)).cast h₁ = M) :
    (a1Spider R δ).compose (Finsupp.single x 1 : WebSpace R _)
        (Finsupp.single y 1 : WebSpace R _) =
      castLin R h₂ (rotateLin R _ a.length (stitchLin R δ b.length (c * a).length
        (Finsupp.single M 1))) := by
  subst hM
  simp only [LinearSpiderData.compose, SpiderData.midStitch,
    LinearSpiderData.toSpiderData]
  erw [join_single, spider_cast_single _ _ (by simp only [mul_assoc])]
  simp only [spider_rotate_single]
  erw [spider_cast_single _ _ (by simp only [mul_assoc])]
  simp only [spider_stitch_single _ _ _ _ h₃, cast_cast']
  rfl

end Spider

/-- The cup and the cap of two strands juxtaposed and rotated four steps, as the gluing of
`cup ∈ W(∅ · 2)` and `cap ∈ W(2* · ∅)` produces it. -/
def glueCupCap : Spider.CrossinglessMatching (2 + 2 + 0) :=
  (rotate^[(s2 * star s2 * 1).length] (((rainbow 1).join (rainbow 1)).cast
    (n' := ((1 : FreeMonoid Unit) * (s2 * star s2 * 1)).length) rfl)).cast rfl

/-- Two rainbows of `W(2, 2)` juxtaposed and rotated six steps, as the gluing produces it. -/
def glueRainbow : Spider.CrossinglessMatching (2 + 2 + 4) :=
  (rotate^[(s2 * star s2 * s2).length] (((rainbow 2).join (rainbow 2)).cast
    (n' := (s2 * (s2 * star s2 * s2)).length) rfl)).cast rfl

/-- One rotation step moves every point `i ↦ i + 1`: five steps take `0↔1, 2↔5, 3↔4` to the
rainbow.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_m6 : rotate^[5] m6 = rainbow 3 := by
  ext i; fin_cases i <;> decide

/-- `ρ_{a,b}` moves every point `|b|` steps: `ρ_{1,5}` of `0↔1, 2↔5, 3↔4` is the rainbow.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem a1Spider_rotate (δ : ℚ) :
    (a1Spider ℚ δ).rotate s1 s5 (Finsupp.single m6 1 : WebSpace ℚ 6) =
      (Finsupp.single (rainbow 3) 1 : WebSpace ℚ 6) := by
  have e : (a1Spider ℚ δ).rotate s1 s5 = castLin ℚ (n := 6) rfl ∘ₗ rotateLin ℚ 6 5 := rfl
  have h : (castLin ℚ (n := 6) rfl ∘ₗ rotateLin ℚ 6 5) (Finsupp.single m6 1) =
      Finsupp.single (rainbow 3) 1 := by
    rw [LinearMap.comp_apply, castLin, rotateLin, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      rotate_iterate_m6]
    rfl
  rw [e]; exact h

/-- Capping the two ends of one strand closes a loop: the cap of `0↔1` is `δ · ∅`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem capFront_loop (δ : ℚ) :
    capFront ℚ δ 0 (Finsupp.single (rainbow 1) 1) = δ • Finsupp.single (rainbow 0) 1 := by
  rw [capFront, Finsupp.linearCombination_single, one_smul, if_pos (by decide)]
  congr 2; ext i; exact i.elim0

/-- Cup then cap: gluing the cup `∈ W(∅ · 2)` to the cap `∈ W(2* · ∅)` along the two strands
closes one loop, so the composite is `δ` times the empty web.
Catalogue: qt-def-composition-in-the-temperley-lieb-category. -/
theorem temperleyLiebComp_cup_cap {R : Type*} [CommRing R] (δ : R) :
    temperleyLiebComp R δ (a := 1) (b := s2) (c := 1)
        (Finsupp.single (rainbow 1) 1 : WebSpace R 2) (Finsupp.single (rainbow 1) 1) =
      (δ • Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  refine (compose_single (a := 1) (b := s2) (c := 1) δ _ _ rfl rfl rfl rfl glueCupCap
    rfl).trans ?_
  show castLin R (n := 0) (n' := 0) rfl (rotateLin R 0 0 (stitchLin R δ 2 0
    (Finsupp.single (α := Spider.CrossinglessMatching (2 + 2 + 0)) glueCupCap 1))) =
      δ • Finsupp.single (α := Spider.CrossinglessMatching 0) (rainbow 0) 1
  simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
    capFront_single, map_smul, smul_smul]
  rw [if_neg (by decide +kernel), if_pos (by decide +kernel), one_mul]
  exact congrArg (fun m => δ • Finsupp.single m (1 : R))
    (Spider.CrossinglessMatching.ext (funext fun i => i.elim0))

/-- A loop-free gluing: the rainbow of `W(2, 2)` composed with the rainbow of `W(2*, 2)` along
two strands is the rainbow again, with no factor `δ`.
Catalogue: qt-def-composition-in-the-temperley-lieb-category. -/
theorem temperleyLiebComp_rainbow_rainbow {R : Type*} [CommRing R] (δ : R) :
    temperleyLiebComp R δ (a := s2) (b := s2) (c := s2)
        (Finsupp.single (rainbow 2) 1 : WebSpace R 4) (Finsupp.single (rainbow 2) 1) =
      (Finsupp.single (rainbow 2) 1 : WebSpace R 4) := by
  refine (compose_single (a := s2) (b := s2) (c := s2) δ _ _ rfl rfl rfl rfl glueRainbow
    rfl).trans ?_
  show castLin R (n := 4) (n' := 4) rfl (rotateLin R 4 2 (stitchLin R δ 2 4
    (Finsupp.single (α := Spider.CrossinglessMatching (2 + 2 + 4)) glueRainbow 1))) =
      Finsupp.single (α := Spider.CrossinglessMatching 4) (rainbow 2) 1
  simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
    capFront_single, map_smul, smul_smul]
  rw [if_neg (by decide +kernel), if_neg (by decide +kernel), one_mul, one_smul]
  refine congrArg (fun m => Finsupp.single m (1 : R))
    (Spider.CrossinglessMatching.ext (funext fun i => ?_))
  revert i
  decide +kernel

/-- The web of `W(2,3,4,5)` with U-turns only across clasps lies in `B(2,3,4,5)`.
Catalogue: qt-def-clasped-web-space. -/
theorem isClasped_w14 : IsClasped [2, 3, 4, 5] w14 := by unfold IsClasped SameClasp; decide

/-- The rainbow lies in `B(2,2)`; the matching `0↔1, 2↔3` (U-turns inside clasps) does not.
Catalogue: qt-def-clasped-web-space. -/
theorem isClasped_two_two : IsClasped [2, 2] (rainbow 2) ∧ ¬ IsClasped [2, 2] par4 := by
  unfold IsClasped SameClasp; decide

/-- In the quotient `W_4 ↠ W(2,2)`, the web `0↔1, 2↔3` (U-turns inside both clasps) is zero and
the rainbow (both strands joining the two clasps) is not.
Catalogue: qt-def-clasped-web-space. -/
theorem claspedWebQuotient_two_two :
    Submodule.mkQ _ (Finsupp.single par4 1 : WebSpace ℚ 4) = (0 : ClaspedWebQuotient ℚ [2, 2]) ∧
      Submodule.mkQ _ (Finsupp.single (rainbow 2) 1 : WebSpace ℚ 4) ≠
        (0 : ClaspedWebQuotient ℚ [2, 2]) := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2
    (Finsupp.single_mem_supported ℚ 1 isClasped_two_two.2), fun h => ?_⟩
  have h' := (Finsupp.mem_supported' ℚ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h) (rainbow 2)
    (fun hr => hr isClasped_two_two.1)
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans h')

/-- A cut path crossing no strand is minimal.
Catalogue: qt-def-minimal-cut-path. -/
theorem cutPath_isMinimal_of_empty {J K : FreeMonoid Unit}
    {w : Spider.CrossinglessMatching (J * K).length}
    (c : CutPath J K w) (h : c.crossed = 1) : c.IsMinimal := fun c' => by
  rw [h, FreeMonoid.length_one]; exact Nat.zero_le _

/-- The rainbow `0 ↔ 3, 1 ↔ 2` of `W(2, 2)` has a cut path separating its first two points from
its last two (crossing both strands, the pieces being rainbows).
Catalogue: qt-def-minimal-cut-path. -/
theorem nonempty_cutPath_rainbow : Nonempty (CutPath s2 s2 (rainbow 2)) :=
  ⟨{ crossed := s2, inner := rainbow 2, outer := rainbow 2
     compose_eq := temperleyLiebComp_rainbow_rainbow }⟩

/-- A cut path cutting off one boundary point crosses a strand (a matching of one point does
not exist).
Catalogue: qt-def-minimal-cut-path. -/
theorem cutPath_crossed_ne_one {K : FreeMonoid Unit}
    {w : Spider.CrossinglessMatching (s1 * K).length} (c : CutPath s1 K w) : c.crossed ≠ 1 := by
  intro h
  have hl : (s1 * c.crossed).length = 1 := by rw [h]; rfl
  exact (c.inner.cast hl).ne_self 0 (Subsingleton.elim _ _)

/-- A cut path of the rainbow `0 ↔ 3, 1 ↔ 2` of `W(2, 2)` (`J = K = 2` strands) crossing both of
its strands: the pieces on `J`'s and on `K`'s side are both rainbows of `W(2, 2)`, and gluing them
along the two crossed strands gives back the rainbow with no closed loop, for every loop value `δ`.
Kuperberg, Spiders for rank 2 Lie algebras, p. 9.
Catalogue: qt-def-minimal-cut-path. -/
def cutRainbow_prepWitness : CutPath s2 s2 (rainbow 2) where
  crossed := s2
  inner := rainbow 2
  outer := rainbow 2
  compose_eq := temperleyLiebComp_rainbow_rainbow

/-- `h = diag(1, −1)` as an element of `sl₂(ℚ)`. -/
def hSl : sl (Fin 2) ℚ :=
  ⟨!![1, 0; 0, -1], by
    show Matrix.trace !![(1 : ℚ), 0; 0, -1] = 0
    rw [Matrix.trace_fin_two_of]; norm_num⟩

/-- `V₁` is the defining representation: `A · x_k = Σᵢ A i k xᵢ`.
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem slTwoRep_one_X (A : sl (Fin 2) ℚ) (k : Fin 2) :
    ((slTwoRep ℚ 1 A ⟨X k, isHomogeneous_X ℚ k⟩ : homogeneousSubmodule (Fin 2) ℚ 1) :
      MvPolynomial (Fin 2) ℚ) = ∑ i, A.1 i k • X i := by
  show glTwoDerivation ℚ A.1 (X k) = _
  fin_cases k <;> simp [glTwoDerivation, Fin.sum_univ_two, Derivation.add_apply,
    Derivation.smul_apply, pderiv_X]

/-- `V₀` is the trivial representation: every `A ∈ sl₂` acts on the constants by `0`.
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem slTwoRep_zero (A : sl (Fin 2) ℚ) (p : homogeneousSubmodule (Fin 2) ℚ 0) :
    slTwoRep ℚ 0 A p = 0 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp
    (Nat.le_zero.mp ((mem_homogeneousSubmodule _ _).1 hp).totalDegree_le)⟩
  apply Subtype.ext
  show glTwoDerivation ℚ A.1 (C c) = 0
  simp [glTwoDerivation]

/-- The weights of `h = diag(1, −1)` on `V₂`: `x₀²`, `x₀x₁`, `x₁²` have weights `2, 0, −2`
(`x₀^k x₁^{2−k}` has weight `2k − 2`).
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem slTwoRep_two_h_weights :
    ((slTwoRep ℚ 2 hSl ⟨X 0 ^ 2, (isHomogeneous_X ℚ 0).pow 2⟩ :
        homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = 2 * X 0 ^ 2 ∧
      ((slTwoRep ℚ 2 hSl ⟨X 0 * X 1, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)⟩ :
        homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = 0 ∧
      ((slTwoRep ℚ 2 hSl ⟨X 1 ^ 2, (isHomogeneous_X ℚ 1).pow 2⟩ :
        homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = -2 * X 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · show glTwoDerivation ℚ hSl.1 _ = _
    simp [glTwoDerivation, hSl, Fin.sum_univ_two, Derivation.add_apply, Derivation.smul_apply,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

/-- `σ₁` is the determinant pairing: `σ₁(x₀, x₁) = 1`, `σ₁(x₁, x₀) = −1`.
Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_one :
    slTwoContraction ℚ 1 ⟨X 0, isHomogeneous_X ℚ 0⟩ ⟨X 1, isHomogeneous_X ℚ 1⟩ = 1 ∧
      slTwoContraction ℚ 1 ⟨X 1, isHomogeneous_X ℚ 1⟩ ⟨X 0, isHomogeneous_X ℚ 0⟩ = -1 := by
  simp [slTwoContraction, Finset.sum_range_succ, coeff_X, Finsupp.single_eq_single_iff]

/-- The normalisation `1 / C(n, k)`: `σ₂(x₀x₁, x₀x₁) = −1/2`, as `σ₂(v², w²) = σ(v, w)²` forces
(`v = x₀ + x₁`, `w = x₀ − x₁`).
Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_two_mixed :
    slTwoContraction ℚ 2 ⟨X 0 * X 1, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)⟩
      ⟨X 0 * X 1, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)⟩ = -1 / 2 := by
  have : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  simp [this, slTwoContraction, Finset.sum_range_succ, coeff_monomial, Finsupp.ext_iff,
    Fin.forall_fin_two]

/-- Degenerate: `σ₀(1, 1) = σ(v, w)⁰ = 1` on `V₀`.
Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_zero :
    slTwoContraction ℚ 0 ⟨1, isHomogeneous_one (Fin 2) ℚ⟩ ⟨1, isHomogeneous_one (Fin 2) ℚ⟩ = 1 := by
  simp [slTwoContraction]

/-- The characteristic-zero hypothesis is an argument of `slTwoContraction` (the instance is
passed by hand here), as in the source, which assumes characteristic zero (Kuperberg,
Spiders for rank 2 Lie algebras, §2, p. 2).
Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_charZero_argument (F : Type*) [Field F] [inst : CharZero F] (n : ℕ) :
    @slTwoContraction F _ inst n = slTwoContraction F n := rfl

/-- The determinant pairing `σ(v, w) = v₀w₁ − v₁w₀` on `ℚ²`. -/
def detPairing : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 1 - v 1 * w 0) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- At `n = 1`: the defining representation `V₁ = ℚ²` of `sl₂(ℚ)` (matrices acting on
column vectors) is graded self-dual in odd degree, with the determinant pairing as its form.
Catalogue: qt-def-graded-self-dual-representation. -/
theorem gradedSelfDual_V1_odd :
    ∃ G : LieModule.GradedSelfDual ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ),
      G.form = detPairing ∧ G.odd = ⊤ :=
  ⟨{ even := ⊥, odd := ⊤, isCompl := isCompl_bot_top, form := detPairing
     nondegenerate := ⟨fun v h => by
        have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
        simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all,
      fun w h => by
        have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
        simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all⟩
     lie_invariant := fun x v w => by
       obtain ⟨A, hA⟩ := x
       have htr : A 1 1 = -A 0 0 := by
         have h : Matrix.trace A = 0 := hA
         simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
         exact eq_neg_of_add_eq_zero_right h
       simp only [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, detPairing,
         LinearMap.mk₂_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
       rw [htr]; ring
     symm_even := fun v hv w hw => by
       rw [LieSubmodule.mem_bot] at hv hw; simp [hv, hw]
     antisymm_odd := fun v _ w _ => by simp [detPairing]; ring
     even_odd := fun v hv w _ => by rw [LieSubmodule.mem_bot] at hv; simp [hv] }, rfl, rfl⟩

/-- The defining representation `V₁ = ℚ²` of `sl₂(ℚ)` as a graded self-dual representation: the
invariant form is the nondegenerate antisymmetric determinant pairing, so `V₁` sits in odd degree
(Kuperberg's example, `V_n` of `sl(2)` for `n` odd). Kuperberg, Spiders for rank 2 Lie algebras,
p. 11.
Catalogue: qt-def-graded-self-dual-representation. -/
def v1GradedSelfDual_prepWitness : LieModule.GradedSelfDual ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) where
  even := ⊥
  odd := ⊤
  isCompl := isCompl_bot_top
  form := detPairing
  nondegenerate := ⟨fun v h => by
      have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
      simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all,
    fun w h => by
      have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
      simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all⟩
  lie_invariant x v w := by
    obtain ⟨A, hA⟩ := x
    have htr : A 1 1 = -A 0 0 := by
      have h : Matrix.trace A = 0 := hA
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
      exact eq_neg_of_add_eq_zero_right h
    simp only [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, detPairing,
      LinearMap.mk₂_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [htr]; ring
  symm_even v hv w hw := by rw [LieSubmodule.mem_bot] at hv hw; simp [hv, hw]
  antisymm_odd v _ w _ := by simp [detPairing]; ring
  even_odd v hv w _ := by rw [LieSubmodule.mem_bot] at hv; simp [hv]

/-- `V₁ = slTwoRep ℚ 1` as a Lie module over `sl₂(ℚ)`. -/
noncomputable abbrev v1LieRingModule :
    LieRingModule (sl (Fin 2) ℚ) (homogeneousSubmodule (Fin 2) ℚ 1) :=
  LieRingModule.compLieHom _ (slTwoRep ℚ 1)

attribute [local instance] v1LieRingModule

/-- `V₁ = slTwoRep ℚ 1` as a Lie module over `sl₂(ℚ)`. -/
theorem v1LieModule : LieModule ℚ (sl (Fin 2) ℚ) (homogeneousSubmodule (Fin 2) ℚ 1) :=
  LieModule.compLieHom _ (slTwoRep ℚ 1)

attribute [local instance] v1LieModule

/-- At `n = 1`: `V₁ = slTwoRep ℚ 1`, with its antisymmetric contraction `σ₁` as form,
admits no graded self-dual structure with everything even.
Catalogue: qt-def-graded-self-dual-representation. -/
theorem gradedSelfDual_V1_even_ne_top
    (G : LieModule.GradedSelfDual ℚ (sl (Fin 2) ℚ) (homogeneousSubmodule (Fin 2) ℚ 1))
    (hG : G.form = slTwoContraction ℚ 1) : G.even ≠ ⊤ := by
  intro h
  have := G.symm_even ⟨X 0, isHomogeneous_X ℚ 0⟩ (h ▸ LieSubmodule.mem_top _)
    ⟨X 1, isHomogeneous_X ℚ 1⟩ (h ▸ LieSubmodule.mem_top _)
  rw [hG, slTwoContraction_one.1, slTwoContraction_one.2] at this
  norm_num at this

end TemperleyLiebSanity

namespace TemperleyLiebSanity

/-- The binary form `(v₀x₀ + v₁x₁)ⁿ = vⁿ ∈ V_n` of a vector `v ∈ ℚ²`. -/
noncomputable def linPow (n : ℕ) (v : Fin 2 → ℚ) : homogeneousSubmodule (Fin 2) ℚ n :=
  ⟨(C (v 0) * X 0 + C (v 1) * X 1) ^ n, (mem_homogeneousSubmodule _ _).2 (by
    simpa only [one_mul] using
      ((isHomogeneous_C_mul_X (v 0) 0).add (isHomogeneous_C_mul_X (v 1) 1)).pow n)⟩

/-- The rule that determines `σ₂`: `σ₂(v², w²) = σ(v, w)²` for all `v, w ∈ ℚ²`, with
`σ(v, w) = v₀w₁ − v₁w₀` (here the `1 / C(2, 1)` normalisation of the mixed term is what makes the
rule hold). Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_pow_two (v w : Fin 2 → ℚ) :
    slTwoContraction ℚ 2 (linPow 2 v) (linPow 2 w) = (v 0 * w 1 - v 1 * w 0) ^ 2 := by
  have e (a b : ℚ) : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 =
      monomial (Finsupp.single 0 2) (a ^ 2) +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 * a * b) +
        monomial (Finsupp.single 1 2) (b ^ 2) := by
    have h11 : (monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 * a * b) :
        MvPolynomial (Fin 2) ℚ) = C (2 * a * b) * (X 0 * X 1) := by
      rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X, monomial_mul],
        C_mul_monomial, mul_one]
    rw [h11, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  simp [linPow, e, slTwoContraction, Finset.sum_range_succ, coeff_monomial, Finsupp.ext_iff,
    Fin.forall_fin_two]
  ring

/-- On the rainbow `0 ↔ 3, 1 ↔ 2`, joining `0` to `1` sends the strand at `2` to `3` and the
strand at `3` to `2` (not the identity `2 ↦ 2`, not the bare partner `2 ↦ 1`, not `0`).
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem capEnd_rainbow_two : capEnd (rainbow 2) 2 = 3 ∧ capEnd (rainbow 2) 3 = 2 := by
  decide

/-- The web of `W(2,3,4,5)` with U-turns only across clasps lies in the
clasped web space, and the web `0↔1, 2↔3` (U-turns inside clasps) does not lie in `W(2,2)`; so
the clasped web space is neither `⊥` nor `⊤`.
Catalogue: qt-def-clasped-web-space. -/
theorem claspedWebSpace_test :
    (Finsupp.single w14 1 : WebSpace ℚ 14) ∈ claspedWebSpace ℚ [2, 3, 4, 5] ∧
      (Finsupp.single par4 1 : WebSpace ℚ 4) ∉ claspedWebSpace ℚ [2, 2] :=
  ⟨Finsupp.single_mem_supported ℚ 1 isClasped_w14, fun h => one_ne_zero
    (Finsupp.single_eq_same.symm.trans
      ((Finsupp.mem_supported' ℚ _).1 h par4 isClasped_two_two.2))⟩

/-- The strand `0 ↔ 1` of `W(1, 1)` through the strand `0 ↔ 1` of `W(1*, 1)`: one strand. -/
def glueStrand : Spider.CrossinglessMatching (1 + 1 + 2) :=
  (rotate^[(s1 * star s1 * s1).length] (((rainbow 1).join (rainbow 1)).cast
    (n' := (s1 * (s1 * star s1 * s1)).length) rfl)).cast rfl

/-- The empty web of `W(∅ · ∅)` beside the cup of `W(∅* · 2)`, as the gluing produces it. -/
def glueNothingCup : Spider.CrossinglessMatching (0 + 0 + 2) :=
  (rotate^[((1 : FreeMonoid Unit) * star 1 * s2).length] (((rainbow 0).join (rainbow 1)).cast
    (n' := ((1 : FreeMonoid Unit) * (1 * star 1 * s2)).length) rfl)).cast rfl

/-- The cup of `W(∅ · 2)` beside the rainbow of `W(2* · 2)`, as the gluing produces it. -/
def glueCupRainbow : Spider.CrossinglessMatching (2 + 2 + 2) :=
  (rotate^[(s2 * star s2 * s2).length] (((rainbow 1).join (rainbow 2)).cast
    (n' := ((1 : FreeMonoid Unit) * (s2 * star s2 * s2)).length) rfl)).cast rfl

/-- A strand glued to a strand along one point is a strand, with no factor `δ`.
Catalogue: qt-def-composition-in-the-temperley-lieb-category. -/
theorem temperleyLiebComp_strand {R : Type*} [CommRing R] (δ : R) :
    temperleyLiebComp R δ (a := s1) (b := s1) (c := s1)
        (Finsupp.single (rainbow 1) 1 : WebSpace R 2) (Finsupp.single (rainbow 1) 1) =
      (Finsupp.single (rainbow 1) 1 : WebSpace R 2) := by
  refine (compose_single (a := s1) (b := s1) (c := s1) δ _ _ rfl rfl rfl rfl glueStrand
    rfl).trans ?_
  show castLin R (n := 2) (n' := 2) rfl (rotateLin R 2 1 (stitchLin R δ 1 2
    (Finsupp.single (α := Spider.CrossinglessMatching (1 + 1 + 2)) glueStrand 1))) =
      Finsupp.single (α := Spider.CrossinglessMatching 2) (rainbow 1) 1
  simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
    capFront_single, map_smul]
  rw [if_neg (by decide +kernel), one_smul]
  refine congrArg (fun m => Finsupp.single m (1 : R))
    (Spider.CrossinglessMatching.ext (funext fun i => ?_))
  revert i
  decide +kernel

/-- The empty web glued along no strand to the cup is the cup.
Catalogue: qt-def-composition-in-the-temperley-lieb-category. -/
theorem temperleyLiebComp_nothing_cup {R : Type*} [CommRing R] (δ : R) :
    temperleyLiebComp R δ (a := 1) (b := 1) (c := s2)
        (Finsupp.single (rainbow 0) 1 : WebSpace R 0) (Finsupp.single (rainbow 1) 1) =
      (Finsupp.single (rainbow 1) 1 : WebSpace R 2) := by
  refine (compose_single (a := 1) (b := 1) (c := s2) δ _ _ rfl rfl rfl rfl glueNothingCup
    rfl).trans ?_
  show castLin R (n := 2) (n' := 2) rfl (rotateLin R 2 0 (stitchLin R δ 0 2
    (Finsupp.single (α := Spider.CrossinglessMatching (0 + 0 + 2)) glueNothingCup 1))) =
      Finsupp.single (α := Spider.CrossinglessMatching 2) (rainbow 1) 1
  simp only [stitchLin, castLin_single, rotateLin_single]
  refine congrArg (fun m => Finsupp.single m (1 : R))
    (Spider.CrossinglessMatching.ext (funext fun i => ?_))
  revert i
  decide +kernel

/-- The cup of `W(∅ · 2)` glued along two strands to the rainbow of `W(2* · 2)` is the cup, with
no factor `δ`.
Catalogue: qt-def-composition-in-the-temperley-lieb-category. -/
theorem temperleyLiebComp_cup_rainbow {R : Type*} [CommRing R] (δ : R) :
    temperleyLiebComp R δ (a := 1) (b := s2) (c := s2)
        (Finsupp.single (rainbow 1) 1 : WebSpace R 2) (Finsupp.single (rainbow 2) 1) =
      (Finsupp.single (rainbow 1) 1 : WebSpace R 2) := by
  refine (compose_single (a := 1) (b := s2) (c := s2) δ _ _ rfl rfl rfl rfl glueCupRainbow
    rfl).trans ?_
  show castLin R (n := 2) (n' := 2) rfl (rotateLin R 2 0 (stitchLin R δ 2 2
    (Finsupp.single (α := Spider.CrossinglessMatching (2 + 2 + 2)) glueCupRainbow 1))) =
      Finsupp.single (α := Spider.CrossinglessMatching 2) (rainbow 1) 1
  simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
    capFront_single, map_smul, smul_smul]
  rw [if_neg (by decide +kernel), if_neg (by decide +kernel), one_mul, one_smul]
  refine congrArg (fun m => Finsupp.single m (1 : R))
    (Spider.CrossinglessMatching.ext (funext fun i => ?_))
  revert i
  decide +kernel

/-- The cut path of the strand `0 ↔ 1` of `W(1, 1)` crossing its one strand. -/
def cutStrand : CutPath s1 s1 (rainbow 1) where
  crossed := s1
  inner := rainbow 1
  outer := rainbow 1
  compose_eq := temperleyLiebComp_strand

/-- The cut path of the cup of `W(∅ · 2)` crossing no strand. -/
def cutEmpty : CutPath 1 s2 (rainbow 1) where
  crossed := 1
  inner := rainbow 0
  outer := rainbow 1
  compose_eq := temperleyLiebComp_nothing_cup

/-- A cut path of the cup of `W(∅ · 2)` crossing both ends of the cup (two strands). -/
def cutCup : CutPath 1 s2 (rainbow 1) where
  crossed := s2
  inner := rainbow 1
  outer := rainbow 2
  compose_eq := temperleyLiebComp_cup_rainbow

/-- Both directions on explicit cut paths: the cut of the strand of `W(1, 1)` through its one
strand is minimal (rules out ⸤always False⸥), and the cut of the cup of `W(∅ · 2)` through two
strands is not, the empty cut `cutEmpty` crossing none (rules out ⸤always True⸥).
Catalogue: qt-def-minimal-cut-path. -/
theorem cutPath_isMinimal_test : CutPath.IsMinimal cutStrand ∧ ¬ CutPath.IsMinimal cutCup :=
  ⟨fun c' => Nat.one_le_iff_ne_zero.2 fun h =>
      cutPath_crossed_ne_one c' (FreeMonoid.length_eq_zero.1 h),
    fun h => Nat.not_succ_le_zero 1 (h cutEmpty)⟩

/-- The partner map of a juxtaposition is Mathlib's `Fin.addCases` of the two partner maps placed
on the first `a` and the last `b` points: by `Fin.addCases_left` / `Fin.addCases_right`, a point
`castAdd b x` goes to `castAdd b (m₁.partner x)` and a point `natAdd a y` to
`natAdd a (m₂.partner y)`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem join_partner_addCases {a b : ℕ} (m₁ : Spider.CrossinglessMatching a)
    (m₂ : Spider.CrossinglessMatching b) :
    (join m₁ m₂).partner =
        Fin.addCases (fun x => Fin.castAdd b (m₁.partner x))
          (fun y => Fin.natAdd a (m₂.partner y)) ∧
      (∀ x, (join m₁ m₂).partner (Fin.castAdd b x) = Fin.castAdd b (m₁.partner x)) ∧
      ∀ y, (join m₁ m₂).partner (Fin.natAdd a y) = Fin.natAdd a (m₂.partner y) :=
  ⟨rfl, fun x => by simp [join], fun y => by simp [join]⟩

/-- The rainbow's partner map is Mathlib's `Fin.rev`, i.e. `i ↦ 2k − 1 − i` by `Fin.val_rev`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rainbow_partner_rev (k : ℕ) :
    (rainbow k).partner = Fin.rev ∧ ∀ i, ((rainbow k).partner i : ℕ) = k + k - (i + 1) :=
  ⟨rfl, fun i => Fin.val_rev i⟩

/-- The only crossingless matching of two points joins `0` to `1`.
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem partner_zero_of_two (M : Spider.CrossinglessMatching 2) : M.partner 0 = 1 := by
  have h := M.ne_self 0
  revert h; generalize M.partner 0 = j; fin_cases j <;> decide

/-- Stitching the one strand of `W_2` closes a loop: `δ` times the empty web.
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem stitchLin_one_zero (δ : ℚ) (M : Spider.CrossinglessMatching (1 + 1 + 0)) :
    stitchLin ℚ δ 1 0 (Finsupp.single M 1) = (δ • Finsupp.single (rainbow 0) 1 : WebSpace ℚ 0) := by
  rw [stitchLin, LinearMap.comp_apply, LinearMap.comp_apply,
    TemperleyLiebSanity.castLin_single, capAt, LinearMap.comp_apply, LinearMap.comp_apply,
    TemperleyLiebSanity.rotateLin_single, TemperleyLiebSanity.capFront_single,
    if_pos (TemperleyLiebSanity.partner_zero_of_two _), map_smul,
    TemperleyLiebSanity.rotateLin_single, stitchLin, map_smul, TemperleyLiebSanity.castLin_single]
  congr 2
  ext i; exact i.elim0

/-- A closed loop is `δ` times the empty web: the stitch `σ_{x,∅}(β_x)` of one bare strand has
value `δ · ∅` in `W(∅)`, for every loop value `δ` (at `δ = 2` it is twice the empty web).
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem a1Web_loop (δ : ℚ) :
    a1Web ℚ δ (SpiderTerm.stitch (FreeMonoid.of ()) 1 (SpiderTerm.bare (FreeMonoid.of ())) :
      SpiderTerm.Web (FreeMonoid Unit) 1) =
      (δ • Finsupp.single (Spider.CrossinglessMatching.rainbow 0) 1 :
        Spider.CrossinglessMatching.WebSpace ℚ 0) := by
  unfold a1Web
  simp only [SpiderData.compoundWeb]
  erw [TemperleyLiebSanity.spider_stitch_single δ TemperleyLiebSanity.s1 1 _ (by rfl)]
  exact TemperleyLiebSanity.stitchLin_one_zero δ _

/-- The stitch `W_{k+k+p} → W_p` sends a basis web to a power of `δ` times a basis web, the
power and the web not depending on `δ`.
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem stitchLin_single_eq_pow_smul {R : Type*} [CommRing R] (k p : ℕ)
    (x : Spider.CrossinglessMatching (k + k + p)) :
    ∃ (n : ℕ) (y : Spider.CrossinglessMatching p), ∀ δ : R,
      stitchLin R δ k p (Finsupp.single x 1) = δ ^ n • Finsupp.single y 1 := by
  induction k with
  | zero => exact ⟨0, x.cast (by omega), fun δ => by
      rw [stitchLin, TemperleyLiebSanity.castLin_single, pow_zero, one_smul]⟩
  | succ k ih =>
    obtain ⟨n, y, hy⟩ := ih (rotate^[k] (rotate^[k + k + p + 2 - k]
      (x.cast (by omega : k + 1 + (k + 1) + p = k + k + p + 2))).capMatching)
    refine ⟨n + if (rotate^[k + k + p + 2 - k] (x.cast (by omega :
      k + 1 + (k + 1) + p = k + k + p + 2))).partner 0 = 1 then 1 else 0, y, fun δ => ?_⟩
    rw [stitchLin, LinearMap.comp_apply, LinearMap.comp_apply,
      TemperleyLiebSanity.castLin_single, capAt, LinearMap.comp_apply, LinearMap.comp_apply,
      TemperleyLiebSanity.rotateLin_single, TemperleyLiebSanity.capFront_single, map_smul,
      TemperleyLiebSanity.rotateLin_single, map_smul, hy, smul_smul, pow_add]
    split_ifs
    · rw [pow_one, mul_comm]
    · rw [pow_zero, mul_one, one_mul]

/-- Every web, closed loops allowed, is a power `δ ^ n` of the loop value times a loop-free basis
web `m` (a crossingless matching), with `n` and `m` the same for every `δ`. Not claimed: that `n`
is a count of the closed loops of `w` read off the term (the library has no such count).
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem a1Web_eq_pow_smul {R : Type*} [CommRing R] {s : FreeMonoid Unit}
    (w : SpiderTerm.Web (FreeMonoid Unit) s) :
    ∃ (n : ℕ) (m : Spider.CrossinglessMatching s.length), ∀ δ : R,
      a1Web R δ w = (δ ^ n • Finsupp.single m 1 : WebSpace R s.length) := by
  induction w with
  | label l => exact l.elim
  | bare a => exact ⟨0, _, fun δ => by rw [pow_zero, one_smul]; rfl⟩
  | @join a b t t' ih ih' =>
    obtain ⟨n, m, h⟩ := ih
    obtain ⟨n', m', h'⟩ := ih'
    refine ⟨n + n', (m.join m').cast (FreeMonoid.length_mul a b).symm, fun δ => ?_⟩
    change (a1Spider R δ).join a b (a1Web R δ t) (a1Web R δ t') = _
    have e : ∀ (x : (a1Spider R δ).W a) (y : (a1Spider R δ).W b) (c d : R),
        (a1Spider R δ).join a b (c • x) (d • y) = (c * d) • (a1Spider R δ).join a b x y := by
      intro x y c d; rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    rw [h, h']; erw [e, TemperleyLiebSanity.join_single]; rw [pow_add]; rfl
  | rotate a b t ih =>
    obtain ⟨n, m, h⟩ := ih
    refine ⟨n, (rotate^[b.length] m).cast (by simp only [FreeMonoid.length_mul, add_comm]),
      fun δ => ?_⟩
    change (a1Spider R δ).rotate a b (a1Web R δ t) = _
    have e : ∀ (x : (a1Spider R δ).W (a * b)) (c : R),
        (a1Spider R δ).rotate a b (c • x) = c • (a1Spider R δ).rotate a b x := fun x c =>
      map_smul _ c x
    rw [h]; erw [e, TemperleyLiebSanity.spider_rotate_single]; rfl
  | stitch a b t ih =>
    obtain ⟨n, m, h⟩ := ih
    have hn : (a * star a * b).length = a.length + a.length + b.length := by
      rw [FreeMonoid.length_mul, FreeMonoid.length_mul]
      exact congrArg (· + _) (congrArg _ FreeMonoid.length_reverse)
    obtain ⟨n', y, hy⟩ :=
      TemperleyLiebSanity.stitchLin_single_eq_pow_smul (R := R) _ _ (m.cast hn)
    refine ⟨n + n', y, fun δ => ?_⟩
    change (a1Spider R δ).stitch a b (a1Web R δ t) = _
    have e : ∀ (x : (a1Spider R δ).W (a * star a * b)) (c : R),
        (a1Spider R δ).stitch a b (c • x) = c • (a1Spider R δ).stitch a b x := fun x c =>
      map_smul _ c x
    rw [h]; erw [e, TemperleyLiebSanity.spider_stitch_single _ _ _ _ hn, hy]
    exact (smul_smul _ _ _).trans (by rw [pow_add]; rfl)

end TemperleyLiebSanity

open Spider Spider.CrossinglessMatching TemperleyLiebSanity

namespace SpiderTemperleyLiebFallback

/-- The guard of `capMatching` holds for every matching: after joining `0` to `1`, the strand at a
point `i + 2` ends at a point `≥ 2`. -/
theorem two_le_capEnd {k : ℕ} (m : Spider.CrossinglessMatching (k + 2)) (i : Fin k) :
    2 ≤ (m.capEnd (i.addNat 2) : ℕ) := by
  have h0 := m.ne_self 0; have h1 := m.ne_self 1
  have s0 := m.involutive 0; have s1 := m.involutive 1
  have sX := m.involutive (i.addNat 2)
  unfold capEnd
  split_ifs with a b
  · rw [a] at sX
    by_contra hc
    have : m.partner 1 = 0 ∨ m.partner 1 = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_not_le hc) with h | h
      · exact Or.inl (Fin.ext (by simp only [Fin.val_zero]; omega))
      · exact Or.inr (Fin.ext (by simpa using h))
    rcases this with h | h
    · rw [h, sX] at s1
      have := congrArg Fin.val s1; simp only [Fin.val_addNat, Fin.val_one] at this; omega
    · exact h1 h
  · rw [b] at sX
    by_contra hc
    have : m.partner 0 = 0 ∨ m.partner 0 = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_not_le hc) with h | h
      · exact Or.inl (Fin.ext (by simp only [Fin.val_zero]; omega))
      · exact Or.inr (Fin.ext (by simpa using h))
    rcases this with h | h
    · exact h0 h
    · rw [h, sX] at s0
      have := congrArg Fin.val s0; simp only [Fin.val_addNat, Fin.val_zero] at this; omega
  · by_contra hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_not_le hc) with h | h
    · exact a (Fin.ext (by simp only [Fin.val_zero]; omega))
    · exact b (Fin.ext (by simpa using h))

/-- Test for `capMatching` (guard `2 ≤ capEnd` holds): capping the rainbow `0 ↔ 3, 1 ↔ 2` sends
point `0` to `1`, not to the truncated value `0`. -/
theorem capMatching_rainbow_two :
    (capMatching (rainbow 2)).partner 0 = 1 ∧ (capMatching (rainbow 2)).partner 0 ≠ 0 := by
  decide

/-- Test for `capAt` (guard `1 ≤ 2 + 2` holds): capping points `1, 2` of `0 ↔ 1, 2 ↔ 3` at
`δ = 0` closes no loop and gives the basis web, while the fallback caps points `0, 1`, closes a
loop and gives `0`. -/
theorem capAt_par4_ne_fallback :
    capAt ℚ 0 2 1 (Finsupp.single par4 1) ≠
      (rotateLin ℚ 2 1 ∘ₗ capFront ℚ 0 2) (Finsupp.single par4 1) := by
  simp only [capAt, LinearMap.comp_apply, rotateLin_single, capFront_single, map_smul]
  rw [if_neg (by decide +kernel), if_pos (by decide +kernel), one_smul, zero_smul]
  exact Finsupp.single_ne_zero.2 one_ne_zero

end SpiderTemperleyLiebFallback

namespace TemperleyLiebSanity

/-- The web space `W_4` over `ℚ` has dimension `2`: its basis is the set of crossingless matchings
of four points, `0↔1, 2↔3` and the rainbow `0↔3, 1↔2` (the Catalan number `C₂ = 2`). The vector
`[0↔1, 2↔3] + 2 · [rainbow]` has coefficient `2` at the rainbow. A trivial space would have
dimension `0`, a space of functions on the four points dimension `4`.
Catalogue: qt-def-crossingless-matching-temperley-lieb-diagram-basis. -/
theorem finrank_webSpace_four :
    Module.finrank ℚ (WebSpace ℚ 4) = 2 ∧
      (Finsupp.single par4 1 + Finsupp.single (rainbow 2) 2 : WebSpace ℚ 4) (rainbow 2) = 2 := by
  refine ⟨(Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne).trans card_four, ?_⟩
  have h : (rainbow 2 : Spider.CrossinglessMatching 4) ≠ par4 := fun e => by
    have := congrArg (fun m : Spider.CrossinglessMatching 4 => m.partner 0) e
    revert this; decide
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_same, zero_add]

/-- Transporting the matching `0↔1, 2↔5, 3↔4` of six points to `3 + 3` points keeps every strand:
point `2` still ends at `5` and point `0` at `1`. A transport that put the rainbow `i ↔ 5 − i` of
`3 + 3` points in its place would send `2` to `3` and `0` to `5`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem cast_m6_three_add_three :
    (m6.cast (n' := 3 + 3) rfl).partner 2 = 5 ∧ (m6.cast (n' := 3 + 3) rfl).partner 0 = 1 := by
  decide

/-- Juxtaposing the one strand `0↔1` (on the first two points) with the rainbow `0↔3, 1↔2` (on the
last four) gives `0↔1, 2↔5, 3↔4` on six points: the second matching is shifted by two. The other
order would give `0↔3, 1↔2, 4↔5`; without the shift the chords would leave the six points' pairing.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem join_rainbow_one_rainbow_two : (rainbow 1).join (rainbow 2) = m6 := by
  refine Spider.CrossinglessMatching.ext (funext fun i => ?_)
  revert i; decide +kernel

/-- The rainbow on `3 + 3` points joins `i` to `5 − i`: `0↔5, 1↔4, 2↔3` (the nested chords). The
matching of adjacent pairs `0↔1, 2↔3, 4↔5` would send `0` to `1` and `1` to `0`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rainbow_three_partner :
    (rainbow 3).partner 0 = 5 ∧ (rainbow 3).partner 1 = 4 ∧ (rainbow 3).partner 2 = 3 := by
  decide

/-- Capping points `0, 1` of the rainbow `0↔5, 1↔4, 2↔3` closes no loop: the strand `4–1–0–5`
becomes `4↔5`, and with `2, 3, 4, 5` renumbered `0, 1, 2, 3` the result is `0↔1, 2↔3`. Capping
`0↔1, 2↔5, 3↔4` removes the strand `0↔1` and leaves the rainbow `0↔3, 1↔2`. A cap that took the
old partner less two would send the new point `2` (old `4`, partner `1`) to the truncated `0`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem capMatching_rainbow_three_m6 :
    capMatching (k := 4) (rainbow 3) = par4 ∧ capMatching (k := 4) m6 = rainbow 2 := by
  refine ⟨Spider.CrossinglessMatching.ext (funext fun i => ?_),
    Spider.CrossinglessMatching.ext (funext fun i => ?_)⟩ <;> revert i <;> decide +kernel

/-- One rotation step on `W_6` sends twice the rainbow `0↔5, 1↔4, 2↔3` to twice
`0↔1, 2↔5, 3↔4`: point `i` moves to `i + 1` mod `6`, so `0↔5` becomes `1↔0`, `1↔4` becomes
`2↔5` and `2↔3` becomes `3↔4`; the coefficient `2` is kept. The zero map and the identity fail it.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotateLin_rainbow_three :
    rotateLin ℚ 6 1 (Finsupp.single (rainbow 3) 2) = Finsupp.single m6 2 := by
  have h : rotate (n := 6) (rainbow 3) = m6 := by
    refine Spider.CrossinglessMatching.ext (funext fun i => ?_)
    revert i; decide +kernel
  rw [rotateLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Function.iterate_one, h]

/-- Transporting `x = [0↔1, 2↔5, 3↔4] + 2 · [0↔5, 1↔4, 2↔3]` from `W_6` to `W_{3+3}` keeps both
coefficients: `1` at the transported `0↔1, 2↔5, 3↔4` and `2` at the transported rainbow. The zero
map gives `0` at both; a map that swapped the two webs gives `2` and `1`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem castLin_m6_rainbow_three :
    castLin ℚ (n := 6) (n' := 3 + 3) rfl
        (Finsupp.single m6 1 + Finsupp.single (rainbow 3) 2) (m6.cast (n' := 3 + 3) rfl) = 1 ∧
      castLin ℚ (n := 6) (n' := 3 + 3) rfl (Finsupp.single m6 1 + Finsupp.single (rainbow 3) 2)
        ((rainbow 3 : Spider.CrossinglessMatching 6).cast (n' := 3 + 3) rfl) = 2 := by
  have hinj : Function.Injective (Spider.CrossinglessMatching.cast (n := 6) (n' := 3 + 3) rfl) :=
    fun _ _ e => e
  have h : (rainbow 3 : Spider.CrossinglessMatching 6) ≠ m6 := fun e => by
    have := congrArg (fun m : Spider.CrossinglessMatching 6 => m.partner 0) e
    revert this; decide
  rw [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply hinj,
    Finsupp.mapDomain_apply hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]
  norm_num

/-- Capping points `3, 4` of `0↔1, 2↔5, 3↔4` closes the loop `3↔4`: at loop value `3` the result
is `3` times `0↔1, 2↔3` (points `0, 1, 2, 5` renumbered `0, 1, 2, 3`). Capping points `1, 2` joins
`0↔1` and `2↔5` into `0↔5` and closes no loop: the result is the rainbow `0↔3, 1↔2` (points
`0, 3, 4, 5`). A cap always at points `0, 1` would give `3` times the rainbow in both cases.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem capAt_m6_three_one :
    capAt ℚ 3 4 3 (Finsupp.single m6 1) = (3 : ℚ) • Finsupp.single par4 1 ∧
      capAt ℚ 3 4 1 (Finsupp.single m6 1) = Finsupp.single (rainbow 2) 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [capAt, LinearMap.comp_apply, rotateLin_single, capFront_single, map_smul]
  · rw [if_pos (by decide +kernel)]
    refine congrArg (fun m => (3 : ℚ) • Finsupp.single m (1 : ℚ))
      (Spider.CrossinglessMatching.ext (funext fun i => ?_))
    revert i; decide +kernel
  · rw [if_neg (by decide +kernel), one_smul]
    refine congrArg (fun m => Finsupp.single m (1 : ℚ))
      (Spider.CrossinglessMatching.ext (funext fun i => ?_))
    revert i; decide +kernel

end TemperleyLiebSanity

namespace TemperleyLiebSanity

/-- The stitch of two strands `W_{2+2+0} → W_0` at loop value `3`. It glues point `1` to `2`,
then point `0` to `3`. On the rainbow `0↔3, 1↔2` each glue closes a loop, so the value is
`3 ^ 2 = 9` times the empty web. On `0↔1, 2↔3` the first glue joins the two strands into one
and the second closes it, so the value is `3 ^ 1 = 3` times the empty web. A stitch that dropped
the loop factor would give `1` in both cases; one that counted no second cap would give `3` and
`3`; the zero map gives `0`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem stitchLin_rainbow_par4 :
    stitchLin ℚ 3 2 0 (Finsupp.single (α := Spider.CrossinglessMatching (2 + 2 + 0))
        (rainbow 2) 1) = (9 : ℚ) • Finsupp.single (rainbow 0) 1 ∧
      stitchLin ℚ 3 2 0 (Finsupp.single (α := Spider.CrossinglessMatching (2 + 2 + 0))
        par4 1) = (3 : ℚ) • Finsupp.single (rainbow 0) 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
      capFront_single, map_smul, smul_smul]
  · rw [if_pos (by decide +kernel), if_pos (by decide +kernel),
      show (3 : ℚ) * 3 = 9 by norm_num]
    exact congrArg (fun m => (9 : ℚ) • Finsupp.single m (1 : ℚ))
      (Spider.CrossinglessMatching.ext (funext fun i => i.elim0))
  · rw [if_neg (by decide +kernel), if_pos (by decide +kernel), one_mul]
    exact congrArg (fun m => (3 : ℚ) • Finsupp.single m (1 : ℚ))
      (Spider.CrossinglessMatching.ext (funext fun i => i.elim0))

/-- Clasps of lengths `2, 3` hold the points `{0, 1}` and `{2, 3, 4}`. Points `2` and `4` lie in
the second clasp, so they are in one clasp. Point `2` opens the second clasp and point `1` closes
the first, so they are not. A clasp whose upper end were counted in it would put `2` in the
first clasp with `1`; a relation true of every pair would fail the second half, one true of none
the first.
Catalogue: qt-def-clasped-web-space. -/
theorem sameClasp_two_three : SameClasp [2, 3] 2 4 ∧ ¬ SameClasp [2, 3] 2 1 := by
  unfold SameClasp; decide

/-- The matrix `A = [[1, 2], [3, 4]]` acts on `ℚ[x₀, x₁]` by `x_k ↦ Σᵢ A i k xᵢ`, so `x₀ ↦ x₀ + 3x₁`
(the first column) and `x₁ ↦ 2x₀ + 4x₁` (the second). By Leibniz,
`x₀x₁ ↦ (x₀ + 3x₁)x₁ + x₀(2x₀ + 4x₁) = 2x₀² + 5x₀x₁ + 3x₁²`. The transposed action (rows for
columns) would give `x₀ ↦ x₀ + 2x₁` and `3x₀² + 5x₀x₁ + 2x₁²`; the zero map gives `0`.
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem glTwoDerivation_one_two_three_four :
    glTwoDerivation ℚ !![1, 2; 3, 4] (X 0) = X 0 + 3 * X 1 ∧
      glTwoDerivation ℚ !![1, 2; 3, 4] (X 0 * X 1) =
        2 * X 0 ^ 2 + 5 * (X 0 * X 1) + 3 * X 1 ^ 2 := by
  refine ⟨?_, ?_⟩ <;>
  · simp [glTwoDerivation, Fin.sum_univ_two, Derivation.add_apply, Derivation.smul_apply,
      Derivation.leibniz, pderiv_X]
    simp only [Algebra.smul_def, map_ofNat] <;> ring

/-- On the binary quadratic forms `V₂`, the matrix `A = [[1, 2], [3, 4]]` (not in `sl₂`: trace
`5`) sends `x₀² ↦ 2x₀(x₀ + 3x₁) = 2x₀² + 6x₀x₁` and `x₁² ↦ 2x₁(2x₀ + 4x₁) = 4x₀x₁ + 8x₁²`, as
`x₀ ↦ x₀ + 3x₁` and `x₁ ↦ 2x₀ + 4x₁`. The identity would fix both forms, the zero map kill them,
the transposed action give `2x₀² + 4x₀x₁` and `6x₀x₁ + 8x₁²`.
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem glTwoRep_two_squares :
    ((glTwoRep ℚ 2 !![1, 2; 3, 4] ⟨X 0 ^ 2, (isHomogeneous_X ℚ 0).pow 2⟩ :
        homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) =
        2 * X 0 ^ 2 + 6 * (X 0 * X 1) ∧
      ((glTwoRep ℚ 2 !![1, 2; 3, 4] ⟨X 1 ^ 2, (isHomogeneous_X ℚ 1).pow 2⟩ :
        homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) =
        4 * (X 0 * X 1) + 8 * X 1 ^ 2 := by
  refine ⟨?_, ?_⟩ <;>
  · show glTwoDerivation ℚ !![1, 2; 3, 4] _ = _
    simp [glTwoDerivation, Fin.sum_univ_two, Derivation.add_apply, Derivation.smul_apply,
      Derivation.leibniz_pow, pderiv_X]
    simp only [Algebra.smul_def, map_ofNat]
    ring

end TemperleyLiebSanity

namespace TemperleyLiebSanity

/-- One rotation step conjugates the partner map by `finRotate`: the strand at `i` becomes the
strand at `i + 1`. -/
theorem rotate_partner_finRotate {n : ℕ} (m : Spider.CrossinglessMatching n) (i : Fin n) :
    (rotate m).partner (finRotate n i) = finRotate n (m.partner i) := by
  simp only [rotate, Function.comp_apply, Equiv.symm_apply_apply]

/-- `r` steps of `finRotate` move a point `i` of `Fin n` to `(i + r) % n`. -/
theorem finRotate_iterate_val {n : ℕ} (r : ℕ) (i : Fin n) :
    (((finRotate n)^[r] i : Fin n) : ℕ) = ((i : ℕ) + r) % n := by
  induction r with
  | zero => simp only [Function.iterate_zero, id_eq, add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases n with _ | n
    · exact i.elim0
    · rw [finRotate_apply, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, ← add_assoc]

/-- A transported matching keeps the partner of every point, in values. -/
theorem cast_partner_val {n n' : ℕ} (h : n = n') (m : Spider.CrossinglessMatching n)
    (i : Fin n') : ((m.cast h).partner i : ℕ) = m.partner (Fin.cast h.symm i) := by
  subst h; rfl

/-- `r` rotation steps conjugate the partner map by `r` steps of `finRotate`, which sends `i` to
`i + 1` (mod `n`): the strand at `i` becomes the strand at `i + r`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_partner {n : ℕ} (r : ℕ) (m : Spider.CrossinglessMatching n) (i : Fin n) :
    (rotate^[r] m).partner ((finRotate n)^[r] i) = (finRotate n)^[r] (m.partner i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      rotate_partner_finRotate, ih]

/-- The same in values: if `j = (i + r) % n`, the partner of `j` after `r` rotation steps is the
old partner of `i` plus `r`, mod `n`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_partner_val {n : ℕ} (r : ℕ) (m : Spider.CrossinglessMatching n)
    (i j : Fin n) (h : (j : ℕ) = ((i : ℕ) + r) % n) :
    ((rotate^[r] m).partner j : ℕ) = ((m.partner i : ℕ) + r) % n := by
  have hj : j = (finRotate n)^[r] i := Fin.ext (h.trans (finRotate_iterate_val r i).symm)
  rw [hj, rotate_iterate_partner, finRotate_iterate_val]

/-- `n` rotation steps of a matching of `n` points give the matching back.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_self {n : ℕ} (m : Spider.CrossinglessMatching n) : rotate^[n] m = m := by
  have e (i : Fin n) : (finRotate n)^[n] i = i := Fin.ext (by
    rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
  refine Spider.CrossinglessMatching.ext (funext fun i => ?_)
  have := rotate_iterate_partner n m i
  rwa [e, e] at this

/-- Rotating a juxtaposition `m₁ m₂` of `a + b` points by `b` steps puts `m₂` first: this is
`ρ_{a,b} : W(ab) → W(ba)` on basis webs. `b` steps the opposite way fail in general: they fail
on `m6`, see `rotate_iterate_m6_direction`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_join {a b : ℕ} (m₁ : Spider.CrossinglessMatching a)
    (m₂ : Spider.CrossinglessMatching b) :
    rotate^[b] (join m₁ m₂) = (join m₂ m₁).cast (Nat.add_comm b a) := by
  refine Spider.CrossinglessMatching.ext (funext fun j => Fin.ext ?_)
  rw [cast_partner_val]
  obtain ⟨k, rfl⟩ : ∃ k : Fin (b + a), Fin.cast (Nat.add_comm b a) k = j :=
    ⟨Fin.cast (Nat.add_comm b a).symm j, Fin.ext rfl⟩
  rw [Fin.cast_cast, Fin.cast_eq_self]
  induction k using Fin.addCases with
  | left y =>
    have hy := y.isLt
    rw [rotate_iterate_partner_val b _ (Fin.natAdd a y) _ (by
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [show a + (y : ℕ) + b = y + (a + b) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])]
    simp only [join, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
    have := (m₂.partner y).isLt
    rw [show a + ((m₂.partner y : ℕ)) + b = m₂.partner y + (a + b) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  | right x =>
    have hx := x.isLt
    rw [rotate_iterate_partner_val b _ (Fin.castAdd b x) _ (by
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [join, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
    have := (m₁.partner x).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The direction at `n = 6`: four forward steps take `0↔1, 2↔5, 3↔4` to `0↔3, 1↔2, 4↔5`, the
juxtaposition of the rainbow of four points and the strand of two. Four steps the other way
(`i ↦ i − 1`) would end the strand at `0` at `5`, not at `3`.
Catalogue: qt-con-temperley-lieb-category-a1-spider. -/
theorem rotate_iterate_m6_direction :
    rotate^[4] m6 = ((rainbow 2).join (rainbow 1)).cast (Nat.add_comm (2 + 2) (1 + 1)) ∧
      (finRotate 6).symm^[4] (m6.partner ((finRotate 6)^[4] 0)) ≠
        (((rainbow 2).join (rainbow 1)).cast (Nat.add_comm (2 + 2) (1 + 1))).partner 0 := by
  refine ⟨Spider.CrossinglessMatching.ext (funext fun i => ?_), by decide⟩
  revert i; decide

/-- The raising operator `e = [[0, 1], [0, 0]]` of `sl₂(ℚ)` on the binary quadratic forms `V₂`:
`e` acts by `x₀ ∂/∂x₁`, so `x₀² ↦ 0`, `x₀x₁ ↦ x₀²`, `x₁² ↦ 2x₀x₁` (it raises the `h`-weight by
`2`). The transposed action `x_k ↦ Σᵢ A k i xᵢ` (that is `x₁ ∂/∂x₀`) would give `x₀² ↦ 2x₀x₁`
and `x₁² ↦ 0`, the contragredient `−Aᵀ` would give `x₁² ↦ 0`, and the zero map and the identity
miss the third value.
Catalogue: qt-def-irreducible-representations-of-sl-2. -/
theorem slTwoRep_two_raise :
    ∃ E : sl (Fin 2) ℚ, E.1 = !![0, 1; 0, 0] ∧
      ((slTwoRep ℚ 2 E ⟨X 0 ^ 2, (isHomogeneous_X ℚ 0).pow 2⟩ :
          homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = 0 ∧
      ((slTwoRep ℚ 2 E ⟨X 0 * X 1, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)⟩ :
          homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 ∧
      ((slTwoRep ℚ 2 E ⟨X 1 ^ 2, (isHomogeneous_X ℚ 1).pow 2⟩ :
          homogeneousSubmodule (Fin 2) ℚ 2) : MvPolynomial (Fin 2) ℚ) = 2 * (X 0 * X 1) := by
  refine ⟨⟨!![0, 1; 0, 0], by
    show Matrix.trace !![(0 : ℚ), 1; 0, 0] = 0
    rw [Matrix.trace_fin_two_of]; norm_num⟩, rfl, ?_, ?_, ?_⟩ <;>
    show glTwoDerivation ℚ !![0, 1; 0, 0] _ = _ <;>
    simp [glTwoDerivation, Fin.sum_univ_two, Derivation.smul_apply,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  all_goals ring

/-- Two nested closed loops are `δ ^ 2` times the empty web: the stitch `σ_{xx,∅}(β_{xx})` of two
bare strands closes both, for every loop value `δ` (at `δ = 3`, nine times the empty web). A
reading that counted the loops additively (`2δ`, six at `δ = 3`), one that took the factor `δ`
once for any web with loops (three), or one that dropped the loops (one) fails here.
Catalogue: qt-def-web-general-with-closed-loops. -/
theorem a1Web_two_nested_loops (δ : ℚ) :
    a1Web ℚ δ (SpiderTerm.stitch (FreeMonoid.of () * FreeMonoid.of ()) 1
        (SpiderTerm.bare (FreeMonoid.of () * FreeMonoid.of ())) :
      SpiderTerm.Web (FreeMonoid Unit) 1) =
      (δ ^ 2 • Finsupp.single (Spider.CrossinglessMatching.rainbow 0) 1 :
        Spider.CrossinglessMatching.WebSpace ℚ 0) := by
  have key : ∀ M : Spider.CrossinglessMatching (2 + 2 + 0), M = rainbow 2 →
      stitchLin ℚ δ 2 0 (Finsupp.single M 1) = δ ^ 2 • Finsupp.single (rainbow 0) 1 := by
    rintro M rfl
    simp only [stitchLin, capAt, LinearMap.comp_apply, TemperleyLiebSanity.castLin_single,
      TemperleyLiebSanity.rotateLin_single, TemperleyLiebSanity.capFront_single, map_smul,
      smul_smul]
    rw [if_pos (by decide +kernel), if_pos (by decide +kernel), ← pow_two]
    exact congrArg (fun m => δ ^ 2 • Finsupp.single m (1 : ℚ))
      (Spider.CrossinglessMatching.ext (funext fun i => i.elim0))
  unfold a1Web
  simp only [SpiderData.compoundWeb]
  erw [TemperleyLiebSanity.spider_stitch_single δ (FreeMonoid.of () * FreeMonoid.of ()) 1 _
    (by rfl)]
  exact key _ (Spider.CrossinglessMatching.ext (funext fun i => by fin_cases i <;> rfl))

end TemperleyLiebSanity


namespace TemperleyLiebSanity

/-- The crossingless matchings of `n` points are the non-crossing perfect matchings of `Fin n`
counted in `Canon.Lemmas.Combinatorics.NoncrossingMatching`: there are `catalan (n / 2)` of them
when `n` is even (`1, 1, 2, 5, 14, …` for `n = 0, 2, 4, 6, 8, …`) and none when `n` is odd. All
perfect matchings would number `(n - 1)‼` (three for `n = 4`). -/
theorem natCard_crossinglessMatching (n : ℕ) :
    Nat.card (Spider.CrossinglessMatching n) = if Even n then catalan (n / 2) else 0 := by
  have e : Spider.CrossinglessMatching n ≃
      {g : Fin n → Fin n // NoncrossingMatching.IsNoncrossing g} :=
    { toFun := fun m => ⟨m.partner, m.involutive, m.ne_self,
        fun x y h1 h2 h3 => m.noncrossing x y ⟨h1, h2, h3⟩⟩
      invFun := fun g => ⟨g.1, g.2.1, g.2.2.1, fun i j h => g.2.2.2 i j h.1 h.2.1 h.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact NoncrossingMatching.count_eq n

/-- The web space `W_n` over `ℚ` has dimension `catalan (n / 2)` for even `n` and is zero for odd
`n`: its basis is the set of crossingless matchings of `n` points. -/
theorem finrank_webSpace (n : ℕ) :
    Module.finrank ℚ (WebSpace ℚ n) = if Even n then catalan (n / 2) else 0 :=
  (Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne).trans (natCard_crossinglessMatching n)

/-- Over the field with two elements the web space of no points has two elements, the multiples
of the empty matching, and the web space of four points has four, one for each set of the two
crossingless matchings `0↔1, 2↔3` and `0↔3, 1↔2`. -/
theorem natCard_webSpace_zmod_two :
    Nat.card (WebSpace (ZMod 2) 0) = 2 ∧ Nat.card (WebSpace (ZMod 2) 4) = 4 := by
  have key (n : ℕ) :
      Nat.card (WebSpace (ZMod 2) n) = 2 ^ Nat.card (Spider.CrossinglessMatching n) := by
    have : Finite (Spider.CrossinglessMatching n) :=
      Finite.of_injective (fun m => m.partner) fun _ _ h => Spider.CrossinglessMatching.ext h
    rw [Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_zmod]
  rw [key, key, card_zero, card_four]
  exact ⟨rfl, rfl⟩

/-- The crossing pairing `0↔2, 1↔3` of four points is no crossingless matching: point `0` never
ends at point `2`. -/
theorem partner_zero_ne_two (m : Spider.CrossinglessMatching 4) : m.partner 0 ≠ 2 := by
  have key : ∀ a b c d : Fin 4, (∀ i, ![a, b, c, d] i ≠ i) →
      (∀ i, ![a, b, c, d] (![a, b, c, d] i) = i) →
      (∀ i j, ¬ (i < j ∧ j < ![a, b, c, d] i ∧ ![a, b, c, d] i < ![a, b, c, d] j)) →
      a ≠ 2 := by decide
  have hm : m.partner = ![m.partner 0, m.partner 1, m.partner 2, m.partner 3] := by
    funext i; fin_cases i <;> rfl
  exact key _ _ _ _ (hm ▸ m.ne_self) (hm ▸ m.involutive) (hm ▸ m.noncrossing)

/-- The spider join puts the points of its first web first: the strand `0↔1` of `W_2` joined with
the rainbow `0↔3, 1↔2` of `W_4` is `0↔1, 2↔5, 3↔4` in `W_6`. The other order would give
`0↔3, 1↔2, 4↔5`. -/
theorem a1Spider_join_strand_rainbow (δ : ℚ) :
    (a1Spider ℚ δ).join s2 (s2 * s2) (Finsupp.single (rainbow 1) 1 : WebSpace ℚ 2)
        (Finsupp.single (rainbow 2) 1 : WebSpace ℚ 4) =
      (Finsupp.single m6 1 : WebSpace ℚ 6) :=
  (join_single δ s2 (s2 * s2) (rainbow 1) (rainbow 2)).trans
    (congrArg (fun m => Finsupp.single m (1 : ℚ)) join_rainbow_one_rainbow_two)

/-- Capping points `1, 2` of the rainbow `0↔5, 1↔4, 2↔3` joins the strands `1↔4` and `2↔3` into
the strand `3↔4` and closes no loop: at loop value `3` the result is the rainbow `0↔3, 1↔2`
(points `0, 3, 4, 5` renumbered) with coefficient `1`. A cap that brought its two points to the
front by turning the other way would join points `5` and `0`, close the strand `0↔5` into a loop
and give `3` times `0↔1, 2↔3`. -/
theorem capAt_rainbow_three_one :
    capAt ℚ 3 4 1 (Finsupp.single (rainbow 3) 1) = Finsupp.single (rainbow 2) 1 := by
  simp only [capAt, LinearMap.comp_apply, rotateLin_single, capFront_single, map_smul]
  rw [if_neg (by decide +kernel), one_smul]
  refine congrArg (fun m => Finsupp.single m (1 : ℚ))
    (Spider.CrossinglessMatching.ext (funext fun i => ?_))
  revert i; decide +kernel

/-- The space `V_n` of binary forms of degree `n`, on which `slTwoRep ℚ n` acts, has dimension
`n + 1`: its monomials are `x₀ᵏ x₁ⁿ⁻ᵏ`, `0 ≤ k ≤ n`. -/
theorem finrank_homogeneousSubmodule_two (n : ℕ) :
    Module.finrank ℚ (homogeneousSubmodule (Fin 2) ℚ n) = n + 1 := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have hfin : {m : Fin 2 →₀ ℕ | m.degree = n} =
      ((Finset.univ : Finset (Fin 2)).finsuppAntidiag n : Set (Fin 2 →₀ ℕ)) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hfin, LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _),
    Module.finrank_finsupp_self]
  simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.multichoose_two]

/-- Every crossingless matching of four points is `0↔1, 2↔3` or the rainbow `0↔3, 1↔2`. -/
theorem eq_par4_or_rainbow_two (m : Spider.CrossinglessMatching 4) : m = par4 ∨ m = rainbow 2 := by
  have key : ∀ a b c d : Fin 4, (∀ i, ![a, b, c, d] i ≠ i) →
      (∀ i, ![a, b, c, d] (![a, b, c, d] i) = i) →
      (∀ i j, ¬ (i < j ∧ j < ![a, b, c, d] i ∧ ![a, b, c, d] i < ![a, b, c, d] j)) →
      ![a, b, c, d] = ![1, 0, 3, 2] ∨ ![a, b, c, d] = ![3, 2, 1, 0] := by decide
  have hm : m.partner = ![m.partner 0, m.partner 1, m.partner 2, m.partner 3] := by
    funext i; fin_cases i <;> rfl
  rcases key _ _ _ _ (hm ▸ m.ne_self) (hm ▸ m.involutive) (hm ▸ m.noncrossing) with h | h
  · exact Or.inl (Spider.CrossinglessMatching.ext (hm.trans h))
  · exact Or.inr (Spider.CrossinglessMatching.ext
      ((hm.trans h).trans (by funext i; fin_cases i <;> rfl)))

/-- `W(2, 2)` has dimension `1`: of the two webs of `W_4` only the rainbow `0↔3, 1↔2` has no
U-turn, the web `0↔1, 2↔3` has one in each clasp. -/
theorem finrank_claspedWebSpace_two_two : Module.finrank ℚ (claspedWebSpace ℚ [2, 2]) = 1 := by
  have hs : {m : Spider.CrossinglessMatching 4 | m.IsClasped [2, 2]} = {rainbow 2} := by
    ext m
    constructor
    · intro h
      rcases eq_par4_or_rainbow_two m with rfl | rfl
      · exact absurd h isClasped_two_two.2
      · rfl
    · rintro rfl
      exact isClasped_two_two.1
  show Module.finrank ℚ
    (Finsupp.supported ℚ ℚ {m : Spider.CrossinglessMatching 4 | m.IsClasped [2, 2]}) = 1
  rw [hs, (Finsupp.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp

/-- A single clasp leaves no web: both ends of every strand lie in it, so `W(n) = 0` for
`n ≥ 1`. -/
theorem claspedWebSpace_singleton (n : ℕ) (hn : 0 < n) : claspedWebSpace ℚ [n] = ⊥ := by
  have h0 : 0 < [n].sum := by simpa using hn
  have hs : {m : Spider.CrossinglessMatching [n].sum | m.IsClasped [n]} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact h ⟨0, h0⟩ ⟨0, by simp, by simp, by simp, by simp [hn],
      by simp⟩
  rw [claspedWebSpace, hs, Finsupp.supported_empty]

/-- Clasps of one point each forbid nothing: `W(1, 1, 1, 1)` is all of `W_4`. -/
theorem claspedWebSpace_ones : claspedWebSpace ℚ [1, 1, 1, 1] = ⊤ := by
  have key : ∀ i j : Fin 4, SameClasp [1, 1, 1, 1] i j → i = j := by unfold SameClasp; decide
  have hs : {m : Spider.CrossinglessMatching 4 | m.IsClasped [1, 1, 1, 1]} = Set.univ :=
    Set.eq_univ_of_forall fun m i h => m.ne_self i (key _ _ h).symm
  show Finsupp.supported ℚ ℚ
    {m : Spider.CrossinglessMatching 4 | m.IsClasped [1, 1, 1, 1]} = ⊤
  rw [hs, Finsupp.supported_univ]

/-- The two descriptions of `W(n₁, …, n_k)` agree: the quotient map of `W_n` by the span of the
webs with a U-turn restricts to a linear isomorphism from the span of the webs without U-turn
onto the quotient. -/
theorem claspedWebSpace_equiv_quotient (ns : List ℕ) :
    ∃ e : claspedWebSpace ℚ ns ≃ₗ[ℚ] ClaspedWebQuotient ℚ ns,
      ∀ x : claspedWebSpace ℚ ns, e x = Submodule.mkQ _ (x : WebSpace ℚ ns.sum) := by
  have h : IsCompl
      (Finsupp.supported ℚ ℚ {m : Spider.CrossinglessMatching ns.sum | ¬ m.IsClasped ns})
      (claspedWebSpace ℚ ns) := by
    refine ⟨Finsupp.disjoint_supported_supported (Set.disjoint_left.2 fun m h h' => h h'),
      codisjoint_iff.2 ?_⟩
    rw [claspedWebSpace, ← Finsupp.supported_union]
    convert Finsupp.supported_univ (R := ℚ) (M := ℚ)
    ext m
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (em _).symm
  exact ⟨(Submodule.quotientEquivOfIsCompl _ _ h).symm, fun _ => rfl⟩

/-- The quotient `W_4 ↠ W(2, 2)` has dimension `1`: it kills `0↔1, 2↔3` and keeps the rainbow. -/
theorem finrank_claspedWebQuotient_two_two :
    Module.finrank ℚ (ClaspedWebQuotient ℚ [2, 2]) = 1 := by
  obtain ⟨e, -⟩ := claspedWebSpace_equiv_quotient [2, 2]
  rw [← e.finrank_eq, finrank_claspedWebSpace_two_two]

/-- The contraction `σ₁` is invariant under `sl₂(ℚ)`: on the basis `x₀, x₁` of `V₁`,
`σ₁(A · x_i, x_j) + σ₁(x_i, A · x_j) = 0` for every `A` of trace zero. For `i ≠ j` the left side
is the trace of `A` up to sign, so the same fails for a matrix with nonzero trace. -/
theorem slTwoContraction_one_invariant (A : sl (Fin 2) ℚ) (i j : Fin 2) :
    slTwoContraction ℚ 1 (slTwoRep ℚ 1 A ⟨X i, isHomogeneous_X ℚ i⟩)
        ⟨X j, isHomogeneous_X ℚ j⟩ +
      slTwoContraction ℚ 1 ⟨X i, isHomogeneous_X ℚ i⟩
        (slTwoRep ℚ 1 A ⟨X j, isHomogeneous_X ℚ j⟩) = 0 := by
  have htr : A.1 1 1 = -A.1 0 0 := by
    have h : Matrix.trace A.1 = 0 := A.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_right h
  have hrep (k : Fin 2) : ((slTwoRep ℚ 1 A ⟨X k, isHomogeneous_X ℚ k⟩ :
      homogeneousSubmodule (Fin 2) ℚ 1) : MvPolynomial (Fin 2) ℚ) =
      C (A.1 0 k) * X 0 + C (A.1 1 k) * X 1 := by
    rw [slTwoRep_one_X, Fin.sum_univ_two, smul_eq_C_mul, smul_eq_C_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slTwoContraction, Finset.sum_range_succ, hrep, coeff_X, coeff_C_mul,
      Finsupp.single_eq_single_iff, htr]

/-- The monomial `x₀ᵏ x₁ⁿ⁻ᵏ` is a binary form of degree `n`. -/
theorem isHomogeneous_X_pow_mul_X_pow {n k : ℕ} (hk : k ≤ n) :
    (X 0 ^ k * X 1 ^ (n - k) : MvPolynomial (Fin 2) ℚ).IsHomogeneous n := by
  have h := ((isHomogeneous_X ℚ (0 : Fin 2)).pow k).mul
    ((isHomogeneous_X ℚ (1 : Fin 2)).pow (n - k))
  rwa [one_mul, one_mul, Nat.add_sub_cancel' hk] at h

/-- The action of `sl₂` on a binary form is that of the derivation of its matrix. -/
theorem slTwoRep_apply_coe (n : ℕ) (A : sl (Fin 2) ℚ) (p : homogeneousSubmodule (Fin 2) ℚ n) :
    ((slTwoRep ℚ n A p : homogeneousSubmodule (Fin 2) ℚ n) : MvPolynomial (Fin 2) ℚ) =
      glTwoDerivation ℚ A.1 (p : MvPolynomial (Fin 2) ℚ) :=
  rfl

/-- `V_n` has dimension `n + 1`, and `h = diag(1, −1)` acts on its monomial basis with the weights
`n, n − 2, …, −n`: `h · x₀ᵏ x₁ⁿ⁻ᵏ = (2k − n) x₀ᵏ x₁ⁿ⁻ᵏ` for `0 ≤ k ≤ n`. -/
theorem slTwoRep_h_weights (n : ℕ) :
    Module.finrank ℚ (homogeneousSubmodule (Fin 2) ℚ n) = n + 1 ∧
      ∀ (k : ℕ) (hk : k ≤ n),
        ((slTwoRep ℚ n hSl ⟨X 0 ^ k * X 1 ^ (n - k), isHomogeneous_X_pow_mul_X_pow hk⟩ :
            homogeneousSubmodule (Fin 2) ℚ n) : MvPolynomial (Fin 2) ℚ) =
          C ((2 * k : ℚ) - n) * (X 0 ^ k * X 1 ^ (n - k)) := by
  refine ⟨finrank_homogeneousSubmodule_two n, fun k hk => ?_⟩
  rw [slTwoRep_apply_coe]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have hX (i : Fin 2) (j : ℕ) : (j : MvPolynomial (Fin 2) ℚ) * (X i ^ (j - 1) * X i) =
      (j : MvPolynomial (Fin 2) ℚ) * X i ^ j := by
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
  simp [glTwoDerivation, hSl, Fin.sum_univ_two, Derivation.add_apply, Derivation.smul_apply,
    Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  rw [hX 1 m, hX 0 k, show (C 2 : MvPolynomial (Fin 2) ℚ) = 2 from map_ofNat C 2]
  ring

end TemperleyLiebSanity
