import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.StatePowers
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreCusps

/-!
# Closed contexts of a 2-morphism of a pair of points

In the bicategory presented by the relations of precoherent data, a closed context of a 2-morphism
between endomorphisms of the pair of points is, up to pastings and closed 1-morphisms beside it, a
context removing the pairs separately or crossed. Given coherence of cusps, powers of births of
circles are kept by pastings, so contexts with equally many circles on the two sides have one
value at the births.

## Main definitions

* `Bord2.Oriented.Pre.HasCircles`: a closed sentence is a number of circles.
* `Bord2.Oriented.Pre.value`: the value at births of a closed 2-morphism.

## Main results

* `Bord2.Oriented.Pre.exists_isConjugate_canonical`.
* `Bord2.Oriented.Pre.value_eq_of_isConjugate`, `Bord2.Oriented.Pre.value_closing_eq`.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- A closed 1-morphism is that many circles, by pastings. -/
def HasCircles (z : (unit : PreFree) ⟶ unit) (n : ℕ) : Prop :=
  ∃ i : z ≅ endoPow circle n, IsPastingIso cusps i

/-- Two inserted pairs. -/
abbrev doubleCoev : (unit : PreFree) ⟶ tensorObj pair pair := read doubleCoevSentence

/-- The pairs removed separately. -/
abbrev separate : tensorObj pair pair ⟶ (unit : PreFree) := read separateSentence

/-- The pairs removed crossed. -/
abbrev crossed : tensorObj pair pair ⟶ (unit : PreFree) := read crossedSentence

/-- Pasted-isomorphic 1-morphisms have the same numbers of circles. -/
theorem HasCircles.congr {z z' : (unit : PreFree) ⟶ unit} {i : z ≅ z'}
    (hi : IsPastingIso cusps i) {n : ℕ} (h : HasCircles z n) : HasCircles z' n :=
  let ⟨j, hj⟩ := h
  ⟨i.symm ≪≫ j, hi.symm.trans hj⟩

/-- Circles add up under composition. -/
theorem HasCircles.comp {z z' : (unit : PreFree) ⟶ unit} {n m : ℕ} (h : HasCircles z n)
    (h' : HasCircles z' m) : HasCircles (z ≫ z') (n + m) :=
  let ⟨i, hi⟩ := h
  let ⟨j, hj⟩ := h'
  ⟨whiskerRightIso i z' ≪≫ whiskerLeftIso _ j ≪≫ endoPowAdd circle n m,
    (hi.whiskerRight z').trans ((hj.whiskerLeft _).trans (isPastingIso_endoPowAdd n m))⟩

/-- A shuffle of one factor is the identity. -/
theorem isShuffle_one_hom {σ : endoPow circle 1 ≅ endoPow circle 1} (h : IsShuffle circle σ) :
    σ.hom = 𝟙 _ := by
  suffices key : ∀ {n : ℕ} {σ : endoPow circle n ≅ endoPow circle n}, IsShuffle circle σ →
      n ≤ 1 → σ.hom = 𝟙 _ from key h le_rfl
  intro n σ h
  induction h with
  | refl n => exact fun _ => rfl
  | braid n => intro hn; omega
  | @symm n θ _ ih =>
    intro hn
    rw [Iso.symm_hom, ← cancel_mono θ.hom, Iso.inv_hom_id, ih hn]
    simp
  | trans _ _ ih ih' => intro hn; rw [Iso.trans_hom, ih hn, ih' hn, Category.comp_id]
  | succ _ ih => intro hn; rw [whiskerRightIso_hom, ih (by omega), id_whiskerRight]; rfl

variable (hcoh : CuspCoherence)

include hcoh in
/-- The number of circles is unique. -/
theorem HasCircles.unique {z : (unit : PreFree) ⟶ unit} {n m : ℕ} (h : HasCircles z n)
    (h' : HasCircles z m) : n = m :=
  let ⟨i, hi⟩ := h
  let ⟨j, hj⟩ := h'
  (hcoh _ (hi.inv.comp hj.hom)).1

/-- The birth of a circle, as a state. -/
abbrev birth : MonoidalCategoryStruct.tensorUnit ((unit : PreFree) ⟶ unit) ⟶ circle :=
  genCell .circleBirth

include hcoh in
/-- Pastings keep powers of births. -/
theorem statePow_pasting {a b : ℕ} (θ : endoPow circle a ⟶ endoPow circle b)
    (hθ : IsPastingOf cusps θ) : statePow birth a ≫ θ = statePow birth b := by
  obtain ⟨rfl, σ, hσ, rfl⟩ := hcoh θ hθ
  rw [eqToHom_refl, Category.comp_id, hσ.statePow_comp]

/-- A closed 2-morphism from two circles to one, with its charts, at two births. -/
noncomputable abbrev value {f g : (unit : PreFree) ⟶ unit} (x : f ⟶ g)
    (φ : f ≅ endoPow circle 2) (ψ : g ≅ endoPow circle 1) :
    MonoidalCategoryStruct.tensorUnit ((unit : PreFree) ⟶ unit) ⟶ endoPow circle 1 :=
  statePow birth 2 ≫ φ.inv ≫ x ≫ ψ.hom

include hcoh in
/-- Conjugate 2-morphisms have one value, in any charts. -/
theorem value_eq_of_isConjugate {f g f' g' : (unit : PreFree) ⟶ unit} {x : f ⟶ g}
    {x' : f' ⟶ g'} (h : IsConjugate cusps x x') {φ : f ≅ endoPow circle 2}
    {ψ : g ≅ endoPow circle 1} {φ' : f' ≅ endoPow circle 2} {ψ' : g' ≅ endoPow circle 1}
    (hφ : IsPastingIso cusps φ) (hψ : IsPastingIso cusps ψ) (hφ' : IsPastingIso cusps φ')
    (hψ' : IsPastingIso cusps ψ') : value x φ ψ = value x' φ' ψ' := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  have one : ∀ θ : endoPow circle 1 ⟶ endoPow circle 1, IsPastingOf cusps θ → θ = 𝟙 _ := by
    intro θ hθ
    obtain ⟨_, σ, hσ, rfl⟩ := hcoh θ hθ
    rw [eqToHom_refl, Category.comp_id]
    exact isShuffle_one_hom hσ
  have hx : x = i.hom ≫ x' ≫ j.inv := by rw [← Category.assoc, ← e]; simp
  have hψe : j.inv ≫ ψ.hom = ψ'.hom := by
    have := one (ψ'.inv ≫ j.inv ≫ ψ.hom) (hψ'.inv.comp (hj.inv.comp hψ.hom))
    rw [← cancel_epi ψ'.inv, this, Iso.inv_hom_id]
  have hφe := statePow_pasting hcoh (φ.inv ≫ i.hom ≫ φ'.hom) (hφ.inv.comp (hi.hom.comp hφ'.hom))
  simp only [value, hx, Category.assoc, hψe]
  conv_rhs => rw [← hφe]
  simp

/-- A closing of a 2-morphism of a pair is, up to conjugation and closed 1-morphisms beside it,
the closing that removes the pairs separately or the one that removes them crossed. -/
theorem exists_isConjugate_canonical {u v : pair ⟶ pair} (η : u ⟶ v) (w : PreFree)
    (h : unit ⟶ tensorObj pair w) (k : tensorObj pair w ⟶ unit) :
    ∃ z : (unit : PreFree) ⟶ unit,
      IsConjugate cusps (inContext w h k η) (inContext pair doubleCoev separate η ▷ z) ∨
        IsConjugate cusps (inContext w h k η) (inContext pair doubleCoev crossed η ▷ z) := by
  obtain ⟨m, i₀, hi₀⟩ := Oriented.exists_iso_doubleCoev (w := ⟨w.word⟩) h
  obtain ⟨z, hz⟩ := Oriented.exists_iso_pairs
    (tensorHom (𝟙 Oriented.pair) m ≫ (k : tensorObj Oriented.pair ⟨w.word⟩ ⟶ unit))
  obtain ⟨i, hi⟩ := exists_iso_of_presented hi₀.hom
  refine ⟨read z, ?_⟩
  have e : IsConjugate cusps (inContext w h k η)
      (inContext pair doubleCoev (tensorHom (𝟙 pair) (read m) ≫ k) η) :=
    (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      (((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.tensor_id_slide η (read m)).whiskerRight k).trans
          (IsConjugate.whiskerRight_comp _ _ _))).whiskerLeft _))
  have back : ∀ (K : tensorObj pair pair ⟶ (unit : PreFree)),
      IsConjugate cusps (inContext pair doubleCoev (K ≫ read z) η)
        (inContext pair doubleCoev K η ▷ read z) := fun K =>
    ((IsConjugate.whiskerRight_comp _ _ _).symm.whiskerLeft _).trans
      (IsConjugate.whisker_assoc _ _ _).symm
  rcases hz with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩ <;> obtain ⟨j, hj⟩ := exists_iso_of_presented hj₀.hom
  · exact .inl (e.trans (((IsConjugate.congr_whiskerRight _ hj).whiskerLeft _).trans (back _)))
  · exact .inr (e.trans (((IsConjugate.congr_whiskerRight _ hj).whiskerLeft _).trans (back _)))

/-- Conjugate 2-morphisms have as many circles at their ends. -/
theorem HasCircles.of_isConjugate {f g f' g' : (unit : PreFree) ⟶ unit} {x : f ⟶ g}
    {x' : f' ⟶ g'} (h : IsConjugate cusps x x') {a b : ℕ} (hf : HasCircles f a)
    (hg : HasCircles g b) : HasCircles f' a ∧ HasCircles g' b :=
  let ⟨_, _, hi, hj, _⟩ := h
  ⟨hf.congr hi, hg.congr hj⟩

include hcoh in
/-- Two closings of a 2-morphism of a pair, each from two circles to one, have one value, if the
separate and the crossed closing cannot both lose a circle. -/
theorem value_closing_eq {u v : pair ⟶ pair} (η : u ⟶ v)
    (hexcl : ∀ a a', HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ separate) (a + 1) →
      HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ separate) a →
      HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ crossed) (a' + 1) →
      ¬ HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ crossed) a')
    {w : PreFree} {h : unit ⟶ tensorObj pair w} {k : tensorObj pair w ⟶ unit}
    {φ : h ≫ tensorHom u (𝟙 w) ≫ k ≅ endoPow circle 2}
    {ψ : h ≫ tensorHom v (𝟙 w) ≫ k ≅ endoPow circle 1}
    (hφ : IsPastingIso cusps φ) (hψ : IsPastingIso cusps ψ)
    {w' : PreFree} {h' : unit ⟶ tensorObj pair w'} {k' : tensorObj pair w' ⟶ unit}
    {φ' : h' ≫ tensorHom u (𝟙 w') ≫ k' ≅ endoPow circle 2}
    {ψ' : h' ≫ tensorHom v (𝟙 w') ≫ k' ≅ endoPow circle 1}
    (hφ' : IsPastingIso cusps φ') (hψ' : IsPastingIso cusps ψ') :
    value (inContext w h k η) φ ψ = value (inContext w' h' k' η) φ' ψ' := by
  obtain ⟨z, hz⟩ := exists_isConjugate_canonical η w h k
  obtain ⟨z', hz'⟩ := exists_isConjugate_canonical η w' h' k'
  obtain ⟨n, hn⟩ : ∃ n, HasCircles z n := exists_iso_endoPow z
  obtain ⟨n', hn'⟩ : ∃ n, HasCircles z' n := exists_iso_endoPow z'
  -- the number of circles beside a closing, from the counts at its two ends
  have count : ∀ {K : tensorObj pair pair ⟶ (unit : PreFree)} {z : (unit : PreFree) ⟶ unit}
      {n : ℕ}, HasCircles z n → HasCircles ((doubleCoev ≫ tensorHom u (𝟙 pair) ≫ K) ≫ z) 2 →
      HasCircles ((doubleCoev ≫ tensorHom v (𝟙 pair) ≫ K) ≫ z) 1 →
      ∃ a, a + n = 1 ∧ HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ K) (a + 1) ∧
        HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ K) a := by
    intro K z n hz hu hv
    obtain ⟨a, ha⟩ : ∃ a, HasCircles (doubleCoev ≫ tensorHom u (𝟙 pair) ≫ K) a :=
      exists_iso_endoPow _
    obtain ⟨b, hb⟩ : ∃ b, HasCircles (doubleCoev ≫ tensorHom v (𝟙 pair) ≫ K) b :=
      exists_iso_endoPow _
    have e₁ := HasCircles.unique hcoh (ha.comp hz) hu
    have e₂ := HasCircles.unique hcoh (hb.comp hz) hv
    exact ⟨b, e₂, (show a = b + 1 by omega) ▸ ha, hb⟩
  -- two closings of one kind have one value
  have same : ∀ {K : tensorObj pair pair ⟶ (unit : PreFree)},
      IsConjugate cusps (inContext w h k η) (inContext pair doubleCoev K η ▷ z) →
      IsConjugate cusps (inContext w' h' k' η) (inContext pair doubleCoev K η ▷ z') →
      value (inContext w h k η) φ ψ = value (inContext w' h' k' η) φ' ψ' := by
    intro K c c'
    obtain ⟨c₁, c₂⟩ := HasCircles.of_isConjugate c ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    obtain ⟨c₁', c₂'⟩ := HasCircles.of_isConjugate c' ⟨φ', hφ'⟩ ⟨ψ', hψ'⟩
    obtain ⟨a, ea, ha, -⟩ := count hn c₁ c₂
    obtain ⟨a', ea', ha', -⟩ := count hn' c₁' c₂'
    have := HasCircles.unique hcoh ha ha'
    obtain rfl : n = n' := by omega
    obtain ⟨p, hp⟩ := hn
    obtain ⟨p', hp'⟩ := hn'
    exact value_eq_of_isConjugate hcoh (c.trans ((IsConjugate.congr_whiskerRight _
      (hp.trans hp'.symm)).trans c'.symm)) hφ hψ hφ' hψ'
  have mixed : ∀ {z z' : (unit : PreFree) ⟶ unit} {n n' : ℕ}, HasCircles z n → HasCircles z' n' →
      HasCircles ((doubleCoev ≫ tensorHom u (𝟙 pair) ≫ separate) ≫ z) 2 →
      HasCircles ((doubleCoev ≫ tensorHom v (𝟙 pair) ≫ separate) ≫ z) 1 →
      HasCircles ((doubleCoev ≫ tensorHom u (𝟙 pair) ≫ crossed) ≫ z') 2 →
      ¬ HasCircles ((doubleCoev ≫ tensorHom v (𝟙 pair) ≫ crossed) ≫ z') 1 := by
    intro z z' n n' hn hn' h₁ h₂ h₁' h₂'
    obtain ⟨a, -, ha, hb⟩ := count hn h₁ h₂
    obtain ⟨a', -, ha', hb'⟩ := count hn' h₁' h₂'
    exact hexcl a a' ha hb ha' hb'
  rcases hz with c | c <;> rcases hz' with c' | c'
  · exact same c c'
  · obtain ⟨c₁, c₂⟩ := HasCircles.of_isConjugate c ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    obtain ⟨c₁', c₂'⟩ := HasCircles.of_isConjugate c' ⟨φ', hφ'⟩ ⟨ψ', hψ'⟩
    exact (mixed hn hn' c₁ c₂ c₁' c₂').elim
  · obtain ⟨c₁, c₂⟩ := HasCircles.of_isConjugate c ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    obtain ⟨c₁', c₂'⟩ := HasCircles.of_isConjugate c' ⟨φ', hφ'⟩ ⟨ψ', hψ'⟩
    exact (mixed hn' hn c₁' c₂' c₁ c₂).elim
  · exact same c c'

end Canon.Bord2.Oriented.Pre
