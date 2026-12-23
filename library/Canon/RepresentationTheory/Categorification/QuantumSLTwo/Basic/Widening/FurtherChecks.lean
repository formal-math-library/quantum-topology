import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Basic

universe w v u

namespace KhovanovLauda

open CategoryTheory Bicategory

/-- The letter of a generating 1-morphism: `true` for `E`, `false` for `F`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def Gen.isE : {a b : Weight} → Gen a b → Bool
  | _, _, .E _ => true
  | _, _, .F _ => false

/-- The letter string of a word, read from Lauda's right: the head of the list is the letter of
the first arrow (the one leaving the source), which is the rightmost letter of the printed word.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
def pathLetters {a : Weight} : {b : Weight} → Quiver.Path a b → List Bool
  | _, .nil => []
  | _, .cons p g => pathLetters p ++ [g.isE]

/-- Two generating 1-morphisms with the same ends agree: `E` and `F` never share both ends.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem Gen.heq_of_eq : ∀ {a b a' b' : Weight} (g : Gen a b) (g' : Gen a' b'),
    a = a' → b = b' → HEq g g'
  | _, _, _, _, .E _, .E _, h, _ => by cases h; rfl
  | _, _, _, _, .E k, .F k', h, h' => by
    have h1 : (k : ℤ) = k' + 2 := h
    have h2 : (k + 2 : ℤ) = k' := h'
    omega
  | _, _, _, _, .F k, .E k', h, h' => by
    have h1 : (k + 2 : ℤ) = k' := h
    have h2 : (k : ℤ) = k' + 2 := h'
    omega
  | _, _, _, _, .F _, .F _, _, h' => by cases h'; rfl

/-- A generating 1-morphism is determined by its ends.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem Gen.subsingleton (a b : Weight) : Subsingleton (Gen a b) :=
  ⟨fun g g' => eq_of_heq (Gen.heq_of_eq g g' rfl rfl)⟩

/-- The target of a word is `m = n + 2(#E − #F)`, counted on its letter string.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem target_eq_pathLetters {a : ℤ} : ∀ {b : Weight} (p : @Quiver.Path Weight _ a b),
    @Eq ℤ b (a + 2 * (((pathLetters p).count true : ℕ) - ((pathLetters p).count false : ℕ) : ℤ))
  | _, .nil => by simp [pathLetters]
  | _, .cons p g => by
    have ih := target_eq_pathLetters p
    cases g <;> simp [pathLetters, Gen.isE] <;> omega

/-- A word is determined by its letter string read from Lauda's right.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem eq_of_pathLetters_eq {a : ℤ} : ∀ {b : Weight} (p q : @Quiver.Path Weight _ a b),
    pathLetters p = pathLetters q → p = q
  | _, .nil, .nil, _ => rfl
  | _, .nil, .cons _ _, h => by simp [pathLetters] at h
  | _, .cons _ _, .nil, h => by simp [pathLetters] at h
  | _, .cons (b := c) p g, .cons (b := c') q g', h => by
    have h1 := (List.append_inj' h rfl).1
    have hc : c = c' := by
      have hp := target_eq_pathLetters p
      have hq := target_eq_pathLetters q
      rw [h1] at hp
      exact hp.trans hq.symm
    subst hc
    rw [eq_of_pathLetters_eq p q h1, (Gen.subsingleton _ _).elim g g']

/-- Every letter string `l` with `m = n + 2(#E − #F)` is the letter string of a word `n → m`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem exists_path_pathLetters_eq (a : ℤ) (l : List Bool) : ∀ (b : ℤ),
    b = a + 2 * ((l.count true : ℕ) - (l.count false : ℕ) : ℤ) →
      ∃ p : @Quiver.Path Weight _ a b, pathLetters p = l := by
  induction l using List.reverseRecOn with
  | nil =>
    intro b hb
    have hb' : b = a := by simpa using hb
    subst hb'
    exact ⟨.nil, rfl⟩
  | append_singleton l x ih =>
    intro b hb
    cases x
    · obtain ⟨p, hp⟩ := ih (b + 2) (by simp at hb; omega)
      exact ⟨p.cons (Gen.F b), by simp [pathLetters, hp, Gen.isE]⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = k + 2 := ⟨b - 2, by omega⟩
      obtain ⟨p, hp⟩ := ih k (by simp at hb; omega)
      exact ⟨p.cons (Gen.E k), by simp [pathLetters, hp, Gen.isE]⟩

/-- The paths `n → m` correspond bijectively to the letter strings read from Lauda's right
(head = the letter of the first arrow, the rightmost printed letter) with `m = n + 2(#E − #F)`.
See more: Lauda, A categorification of quantum sl(2), §5.2, unnumbered ('The generators of U*').
Catalogue: qt-con-khovanov-lauda-2-category-categorifying-quantum-sl-2. -/
theorem pathLetters_bijective (n m : ℤ) :
    Function.Bijective (fun p : @Quiver.Path Weight _ n m =>
      (⟨pathLetters p, target_eq_pathLetters p⟩ :
        {l : List Bool // m = n + 2 * ((l.count true : ℕ) - (l.count false : ℕ) : ℤ)})) := by
  refine ⟨fun p q h => eq_of_pathLetters_eq p q (congrArg Subtype.val h), fun ⟨l, hl⟩ => ?_⟩
  obtain ⟨p, hp⟩ := exists_path_pathLetters_eq n l m hl
  exact ⟨p, Subtype.ext hp⟩

end KhovanovLauda
