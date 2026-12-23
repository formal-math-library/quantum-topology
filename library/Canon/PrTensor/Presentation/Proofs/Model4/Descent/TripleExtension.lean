import Canon.PrTensor.Presentation.Proofs.Model.QuadrupleExtension

/-!
# Descent from two and three relative Deligne–Kelly products

A transformation of functors of several variables, cocontinuous linear in each, whose variables
range over relative Deligne–Kelly products, is the same as a family on pure tensors that is
natural in every factor and commutes with the balancing of every product.

* `exists_pairTrans`, `exists_pairIso`: two products, from a family on quadruples.
* `tripleTrans_ext`, `exists_tripleTrans`: three products.
* `exists_tripleTrans_of_simultaneous`: the same with the three balancings at once, each in terms
  of `map₃`.
* `hom_ext₃`: natural families of three variables agree as soon as they agree on pure tensors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open Canon
open BraidedDualizability.TensModel

universe w v u u₁ u₂ u₃ u₁' u₂' u₃' u₁'' u₂'' u₃'' u₁''' u₂''' u₃'''

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {D' : Type u₁'} [Category.{v} D'] [MonoidalCategory D']
  {M' : Type u₂'} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  {N' : Type u₃'} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Preadditive R'] [Linear k R']
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {B : BalancedFunctor k D M N R} {B' : BalancedFunctor k D' M' N' R'}
  (hB : B.IsBalancedDeligneKellyProduct) (hB' : B'.IsBalancedDeligneKellyProduct)

/-- The pure tensor of two objects under a balanced functor. -/
abbrev pureTensor (B : BalancedFunctor k D M N R) (m : M) (n : N) : R :=
  (B.toFunctor.obj m).obj n

section Map

variable {R₁ R₂ R₃ L₀ : Type*} [Category R₁] [Category R₂] [Category R₃] [Category L₀]
  (K : R₁ ⥤ R₂ ⥤ R₃ ⥤ L₀)

/-- The action of a functor of three variables on three morphisms at once. -/
def map₃ {a a' : R₁} {b b' : R₂} {c c' : R₃} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ((K.obj a).obj b).obj c ⟶ ((K.obj a').obj b').obj c' :=
  ((K.map f).app b).app c ≫ ((K.obj a').map g).app c ≫ ((K.obj a').obj b').map h

/-- The action on three morphisms at once respects composition. -/
theorem map₃_comp {a a' a'' : R₁} {b b' b'' : R₂} {c c' c'' : R₃} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c'') :
    map₃ K (f ≫ f') (g ≫ g') (h ≫ h') = map₃ K f g h ≫ map₃ K f' g' h' := by
  simp only [map₃, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have e₁ := congr_app ((K.map f').naturality g) c
  have e₂ := ((K.map f').app b').naturality h
  have e₃ := ((K.obj a'').map g').naturality h
  simp only [NatTrans.comp_app] at e₁
  rw [reassoc_of% e₂, reassoc_of% e₃, ← reassoc_of% e₁]

/-- The action on one morphism in the first variable. -/
theorem map₃_fst {a a' : R₁} (f : a ⟶ a') (b : R₂) (c : R₃) :
    map₃ K f (𝟙 b) (𝟙 c) = ((K.map f).app b).app c := by
  simp [map₃]

/-- The action on one morphism in the second variable. -/
theorem map₃_snd (a : R₁) {b b' : R₂} (g : b ⟶ b') (c : R₃) :
    map₃ K (𝟙 a) g (𝟙 c) = ((K.obj a).map g).app c := by
  simp [map₃]

/-- The action on one morphism in the third variable. -/
theorem map₃_trd (a : R₁) (b : R₂) {c c' : R₃} (h : c ⟶ c') :
    map₃ K (𝟙 a) (𝟙 b) h = ((K.obj a).obj b).map h := by
  simp [map₃]

instance {a a' : R₁} {b b' : R₂} {c c' : R₃} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') [IsIso f]
    [IsIso g] [IsIso h] : IsIso (map₃ K f g h) :=
  inferInstanceAs (IsIso (_ ≫ _ ≫ _))

/-- An action on three morphisms with two composites around an action in the first variable. -/
theorem map₃_factor_fst {a a' : R₁} {b b' b'' : R₂} {c c' c'' : R₃} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c'') :
    map₃ K f (g ≫ g') (h ≫ h') =
      map₃ K (𝟙 a) g h ≫ ((K.map f).app b').app c' ≫ map₃ K (𝟙 a') g' h' := by
  rw [← map₃_fst K f b' c', ← map₃_comp, ← map₃_comp]
  simp

/-- An action on three morphisms with two composites around an action in the second variable. -/
theorem map₃_factor_snd {a a' a'' : R₁} {b b' : R₂} {c c' c'' : R₃} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (h : c ⟶ c') (h' : c' ⟶ c'') :
    map₃ K (f ≫ f') g (h ≫ h') =
      map₃ K f (𝟙 b) h ≫ ((K.obj a').map g).app c' ≫ map₃ K f' (𝟙 b') h' := by
  rw [← map₃_snd K a' g c', ← map₃_comp, ← map₃_comp]
  simp

/-- An action on three morphisms with two composites around an action in the third variable. -/
theorem map₃_factor_trd {a a' a'' : R₁} {b b' b'' : R₂} {c c' : R₃} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') :
    map₃ K (f ≫ f') (g ≫ g') h =
      map₃ K f g (𝟙 c) ≫ ((K.obj a').obj b').map h ≫ map₃ K f' g' (𝟙 c') := by
  rw [← map₃_trd K a' b' h, ← map₃_comp, ← map₃_comp]
  simp

end Map

section Pair

variable {H H' : R ⥤ R' ⥤ L} (hH₁ : ∀ r', IsCocontinuousLinear k (H.flip.obj r'))
  (hH₂ : ∀ r, IsCocontinuousLinear k (H.obj r))
  (hH'₁ : ∀ r', IsCocontinuousLinear k (H'.flip.obj r'))
  (hH'₂ : ∀ r, IsCocontinuousLinear k (H'.obj r))
  (t : ∀ m n m' n', (H.obj (pureTensor B m n)).obj (pureTensor B' m' n') ⟶
    (H'.obj (pureTensor B m n)).obj (pureTensor B' m' n'))
  (l₁ : ∀ {m₀ m : M} (f : m₀ ⟶ m) n m' n',
    (H.map ((B.toFunctor.map f).app n)).app _ ≫ t m n m' n' =
      t m₀ n m' n' ≫ (H'.map ((B.toFunctor.map f).app n)).app _)
  (r₁ : ∀ m {n₀ n : N} (g : n₀ ⟶ n) m' n',
    (H.map ((B.toFunctor.obj m).map g)).app _ ≫ t m n m' n' =
      t m n₀ m' n' ≫ (H'.map ((B.toFunctor.obj m).map g)).app _)
  (b₁ : ∀ m d n m' n', (H.map (B.balance m d n).hom).app _ ≫ t m (d ⊙ₗ n) m' n' =
    t (m ⊙ᵣ d) n m' n' ≫ (H'.map (B.balance m d n).hom).app _)
  (l₂ : ∀ m n {m₀ m' : M'} (f : m₀ ⟶ m') n',
    (H.obj _).map ((B'.toFunctor.map f).app n') ≫ t m n m' n' =
      t m n m₀ n' ≫ (H'.obj _).map ((B'.toFunctor.map f).app n'))
  (r₂ : ∀ m n m' {n₀ n' : N'} (g : n₀ ⟶ n'),
    (H.obj _).map ((B'.toFunctor.obj m').map g) ≫ t m n m' n' =
      t m n m' n₀ ≫ (H'.obj _).map ((B'.toFunctor.obj m').map g))
  (b₂ : ∀ m n m' d n', (H.obj _).map (B'.balance m' d n').hom ≫ t m n m' (d ⊙ₗ n') =
    t m n (m' ⊙ᵣ d) n' ≫ (H'.obj _).map (B'.balance m' d n').hom)

include hB hB' hH₁ hH₂ hH'₁ hH'₂ l₁ r₁ b₁ l₂ r₂ b₂

/-- A family on quadruples, natural in each object and commuting with both balancings, extends
to a transformation of bifunctors out of two relative Deligne–Kelly products. -/
theorem exists_pairTrans : ∃ τ : H ⟶ H', ∀ m n m' n',
    (τ.app (pureTensor B m n)).app (pureTensor B' m' n') = t m n m' n' := by
  choose α hα using fun (m : M) (n : N) =>
    hB'.exists_natTrans (hH₂ (pureTensor B m n)) (hH'₂ (pureTensor B m n)) (t m n)
      (fun f n' => l₂ m n f n')
      (fun m' {_ _} g => r₂ m n m' g) (b₂ m n)
  obtain ⟨τ, hτ⟩ := hB.exists_natTrans₂ hH₁ hH'₁ α
    (fun {m₀ m} f n => hB'.natTrans_ext (hH₂ _) (hH'₂ _) fun m' n' => by
      simpa [hα] using l₁ f n m' n')
    (fun m {n₀ n} g => hB'.natTrans_ext (hH₂ _) (hH'₂ _) fun m' n' => by
      simpa [hα] using r₁ m g m' n')
    (fun m d n => hB'.natTrans_ext (hH₂ _) (hH'₂ _) fun m' n' => by
      simpa [hα] using b₁ m d n m' n')
  exact ⟨τ, fun m n m' n' => by rw [hτ]; exact hα m n m' n'⟩

/-- A family of isomorphisms on quadruples, natural in each object and commuting with both
balancings, extends to an isomorphism of bifunctors out of two relative Deligne–Kelly
products. -/
theorem exists_pairIso (ht : ∀ m n m' n', IsIso (t m n m' n')) :
    ∃ τ : H ≅ H', ∀ m n m' n',
      (τ.hom.app (pureTensor B m n)).app (pureTensor B' m' n') = t m n m' n' := by
  obtain ⟨τ, hτ⟩ := exists_pairTrans hB hB' hH₁ hH₂ hH'₁ hH'₂ t l₁ r₁ b₁ l₂ r₂
    b₂
  obtain ⟨σ, hσ⟩ := exists_pairTrans hB hB' hH'₁ hH'₂ hH₁ hH₂
    (fun m n m' n' => inv (t m n m' n'))
    (fun {m₀ m} f n m' n' => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (l₁ f n m' n').symm)
    (fun m {n₀ n} g m' n' => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (r₁ m g m' n').symm)
    (fun m d n m' n' => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (b₁ m d n m' n').symm)
    (fun m n {m₀ m'} f n' => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (l₂ m n f n').symm)
    (fun m n m' {n₀ n'} g => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (r₂ m n m' g).symm)
    (fun m n m' d n' => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (b₂ m n m' d n').symm)
  exact ⟨⟨τ, σ,
    quadTrans_ext hB hB' hH₂ hH₁ hH₂ hH₁ fun m n m' n' => by simp [hτ, hσ],
    quadTrans_ext hB hB' hH'₂ hH'₁ hH'₂ hH'₁ fun m n m' n' => by simp [hτ, hσ]⟩, hτ⟩

end Pair

variable {D'' : Type u₁''} [Category.{v} D''] [MonoidalCategory D'']
  {M'' : Type u₂''} [Category.{v} M''] [Preadditive M''] [Linear k M'']
  [MonoidalRightAction D'' M'']
  {N'' : Type u₃''} [Category.{v} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction D'' N'']
  {R'' : Type u} [Category.{v} R''] [Preadditive R''] [Linear k R'']
  {B'' : BalancedFunctor k D'' M'' N'' R''} (hB'' : B''.IsBalancedDeligneKellyProduct)

section Triple

variable {H H' : R ⥤ R' ⥤ R'' ⥤ L}
  (hH₁ : ∀ r' r'', IsCocontinuousLinear k ((H.flip.obj r').flip.obj r''))
  (hH₂ : ∀ r r'', IsCocontinuousLinear k ((H.obj r).flip.obj r''))
  (hH₃ : ∀ r r', IsCocontinuousLinear k ((H.obj r).obj r'))
  (hH'₁ : ∀ r' r'', IsCocontinuousLinear k ((H'.flip.obj r').flip.obj r''))
  (hH'₂ : ∀ r r'', IsCocontinuousLinear k ((H'.obj r).flip.obj r''))
  (hH'₃ : ∀ r r', IsCocontinuousLinear k ((H'.obj r).obj r'))

include hB hB' hB'' hH₁ hH₂ hH₃ hH'₁ hH'₂ hH'₃

/-- Natural families of three variables agree as soon as they agree on the pure tensors of the
three relative products. -/
theorem hom_ext₃ (f g : ∀ r r' r'', ((H.obj r).obj r').obj r'' ⟶ ((H'.obj r).obj r').obj r'')
    (f₁ : ∀ {r₀ r : R} (a : r₀ ⟶ r) r' r'',
      ((H.map a).app r').app r'' ≫ f r r' r'' = f r₀ r' r'' ≫ ((H'.map a).app r').app r'')
    (g₁ : ∀ {r₀ r : R} (a : r₀ ⟶ r) r' r'',
      ((H.map a).app r').app r'' ≫ g r r' r'' = g r₀ r' r'' ≫ ((H'.map a).app r').app r'')
    (f₂ : ∀ r {r₀ r' : R'} (a : r₀ ⟶ r') r'',
      ((H.obj r).map a).app r'' ≫ f r r' r'' = f r r₀ r'' ≫ ((H'.obj r).map a).app r'')
    (g₂ : ∀ r {r₀ r' : R'} (a : r₀ ⟶ r') r'',
      ((H.obj r).map a).app r'' ≫ g r r' r'' = g r r₀ r'' ≫ ((H'.obj r).map a).app r'')
    (f₃ : ∀ r r' {r₀ r'' : R''} (a : r₀ ⟶ r''),
      ((H.obj r).obj r').map a ≫ f r r' r'' = f r r' r₀ ≫ ((H'.obj r).obj r').map a)
    (g₃ : ∀ r r' {r₀ r'' : R''} (a : r₀ ⟶ r''),
      ((H.obj r).obj r').map a ≫ g r r' r'' = g r r' r₀ ≫ ((H'.obj r).obj r').map a)
    (h : ∀ m n m' n' m'' n'',
      f (pureTensor B m n) (pureTensor B' m' n') (pureTensor B'' m'' n'') =
        g (pureTensor B m n) (pureTensor B' m' n') (pureTensor B'' m'' n''))
    (r : R) (r' : R') (r'' : R'') :
    f r r' r'' = g r r' r'' :=
  hB.hom_ext (hH₁ r' r'') (hH'₁ r' r'') (fun r => f r r' r'') (fun r => g r r' r'')
    (fun a => f₁ a r' r'') (fun a => g₁ a r' r'')
    (fun m n => hB'.hom_ext (hH₂ _ r'') (hH'₂ _ r'') (fun r' => f _ r' r'')
      (fun r' => g _ r' r'') (fun a => f₂ _ a r'') (fun a => g₂ _ a r'')
      (fun m' n' => hB''.hom_ext (hH₃ _ _) (hH'₃ _ _) (f _ _) (g _ _) (fun a => f₃ _ _ a)
        (fun a => g₃ _ _ a) (h m n m' n') r'') r') r

/-- Transformations of trifunctors that agree on sextuples are equal. -/
theorem tripleTrans_ext {τ τ' : H ⟶ H'}
    (h : ∀ m n m' n' m'' n'',
      ((τ.app (pureTensor B m n)).app (pureTensor B' m' n')).app (pureTensor B'' m'' n'') =
      ((τ'.app (pureTensor B m n)).app (pureTensor B' m' n')).app (pureTensor B'' m'' n'')) :
    τ = τ' := by
  ext r r' r''
  exact hom_ext₃ hB hB' hB'' hH₁ hH₂ hH₃ hH'₁ hH'₂ hH'₃
    (fun r r' r'' => ((τ.app r).app r').app r'') (fun r r' r'' => ((τ'.app r).app r').app r'')
    (fun a r' r'' => congr_app (congr_app (τ.naturality a) r') r'')
    (fun a r' r'' => congr_app (congr_app (τ'.naturality a) r') r'')
    (fun r _ _ a r'' => congr_app ((τ.app r).naturality a) r'')
    (fun r _ _ a r'' => congr_app ((τ'.app r).naturality a) r'')
    (fun r r' _ _ a => ((τ.app r).app r').naturality a)
    (fun r r' _ _ a => ((τ'.app r).app r').naturality a) h r r' r''

variable
  (t : ∀ m n m' n' m'' n'',
    ((H.obj (pureTensor B m n)).obj (pureTensor B' m' n')).obj (pureTensor B'' m'' n'') ⟶
    ((H'.obj (pureTensor B m n)).obj (pureTensor B' m' n')).obj (pureTensor B'' m'' n''))
  (l₁ : ∀ {m₀ m : M} (f : m₀ ⟶ m) n m' n' m'' n'',
    ((H.map ((B.toFunctor.map f).app n)).app _).app _ ≫ t m n m' n' m'' n'' =
      t m₀ n m' n' m'' n'' ≫ ((H'.map ((B.toFunctor.map f).app n)).app _).app _)
  (r₁ : ∀ m {n₀ n : N} (g : n₀ ⟶ n) m' n' m'' n'',
    ((H.map ((B.toFunctor.obj m).map g)).app _).app _ ≫ t m n m' n' m'' n'' =
      t m n₀ m' n' m'' n'' ≫ ((H'.map ((B.toFunctor.obj m).map g)).app _).app _)
  (b₁ : ∀ m d n m' n' m'' n'',
    ((H.map (B.balance m d n).hom).app _).app _ ≫ t m (d ⊙ₗ n) m' n' m'' n'' =
      t (m ⊙ᵣ d) n m' n' m'' n'' ≫ ((H'.map (B.balance m d n).hom).app _).app _)
  (l₂ : ∀ m n {m₀ m' : M'} (f : m₀ ⟶ m') n' m'' n'',
    ((H.obj _).map ((B'.toFunctor.map f).app n')).app _ ≫ t m n m' n' m'' n'' =
      t m n m₀ n' m'' n'' ≫ ((H'.obj _).map ((B'.toFunctor.map f).app n')).app _)
  (r₂ : ∀ m n m' {n₀ n' : N'} (g : n₀ ⟶ n') m'' n'',
    ((H.obj _).map ((B'.toFunctor.obj m').map g)).app _ ≫ t m n m' n' m'' n'' =
      t m n m' n₀ m'' n'' ≫ ((H'.obj _).map ((B'.toFunctor.obj m').map g)).app _)
  (b₂ : ∀ m n m' d n' m'' n'',
    ((H.obj _).map (B'.balance m' d n').hom).app _ ≫ t m n m' (d ⊙ₗ n') m'' n'' =
      t m n (m' ⊙ᵣ d) n' m'' n'' ≫ ((H'.obj _).map (B'.balance m' d n').hom).app _)
  (l₃ : ∀ m n m' n' {m₀ m'' : M''} (f : m₀ ⟶ m'') n'',
    ((H.obj _).obj _).map ((B''.toFunctor.map f).app n'') ≫ t m n m' n' m'' n'' =
      t m n m' n' m₀ n'' ≫ ((H'.obj _).obj _).map ((B''.toFunctor.map f).app n''))
  (r₃ : ∀ m n m' n' m'' {n₀ n'' : N''} (g : n₀ ⟶ n''),
    ((H.obj _).obj _).map ((B''.toFunctor.obj m'').map g) ≫ t m n m' n' m'' n'' =
      t m n m' n' m'' n₀ ≫ ((H'.obj _).obj _).map ((B''.toFunctor.obj m'').map g))
  (b₃ : ∀ m n m' n' m'' d n'',
    ((H.obj _).obj _).map (B''.balance m'' d n'').hom ≫ t m n m' n' m'' (d ⊙ₗ n'') =
      t m n m' n' (m'' ⊙ᵣ d) n'' ≫ ((H'.obj _).obj _).map (B''.balance m'' d n'').hom)

include l₁ r₁ b₁ l₂ r₂ b₂ l₃ r₃ b₃

/-- A family on sextuples, natural in each object and commuting with the three balancings,
extends to a transformation of trifunctors out of three relative Deligne–Kelly products. -/
theorem exists_tripleTrans : ∃ τ : H ⟶ H', ∀ m n m' n' m'' n'',
    ((τ.app (pureTensor B m n)).app (pureTensor B' m' n')).app (pureTensor B'' m'' n'') =
        t m n m' n' m'' n'' := by
  choose α hα using fun (m : M) (n : N) =>
    exists_pairTrans hB' hB'' (fun r'' => hH₂ (pureTensor B m n) r'')
      (fun r' => hH₃ (pureTensor B m n) r')
      (fun r'' => hH'₂ (pureTensor B m n) r'') (fun r' => hH'₃ (pureTensor B m n) r') (t m n)
      (fun f n' m'' n'' => l₂ m n f n' m'' n'') (fun m' {_ _} g m'' n'' => r₂ m n m' g m'' n'')
      (b₂ m n) (fun m' n' {_ _} f n'' => l₃ m n m' n' f n'')
      (fun m' n' m'' {_ _} g => r₃ m n m' n' m'' g) (b₃ m n)
  have eα : ∀ {x y : R} {a b : H.obj x ⟶ H'.obj y},
      (∀ m' n' m'' n'', (a.app (pureTensor B' m' n')).app (pureTensor B'' m'' n'') =
        (b.app (pureTensor B' m' n')).app (pureTensor B'' m'' n'')) → a = b := fun {x y a b} h =>
    quadTrans_ext hB' hB'' (hH₃ x) (hH₂ x) (hH'₃ y) (hH'₂ y) h
  choose γ hγ using fun (r' : R') (r'' : R'') =>
    hB.exists_natTrans (hH₁ r' r'') (hH'₁ r' r'') (fun m n => ((α m n).app r').app r'')
      (fun {m₀ m} f n => congr_app (congr_app (eα
        (a := H.map ((B.toFunctor.map f).app n) ≫ α m n)
        (b := α m₀ n ≫ H'.map ((B.toFunctor.map f).app n))
        fun m' n' m'' n'' => by simpa [hα] using l₁ f n m' n' m'' n'') r') r'')
      (fun m {n₀ n} g => congr_app (congr_app (eα
        (a := H.map ((B.toFunctor.obj m).map g) ≫ α m n)
        (b := α m n₀ ≫ H'.map ((B.toFunctor.obj m).map g))
        fun m' n' m'' n'' => by simpa [hα] using r₁ m g m' n' m'' n'') r') r'')
      (fun m d n => congr_app (congr_app (eα
        (a := H.map (B.balance m d n).hom ≫ α m (d ⊙ₗ n))
        (b := α (m ⊙ᵣ d) n ≫ H'.map (B.balance m d n).hom)
        fun m' n' m'' n'' => by simpa [hα] using b₁ m d n m' n' m'' n'') r') r'')
  have n₂ : ∀ (r : R) {r₀ r' : R'} (a : r₀ ⟶ r') r'',
      ((H.obj r).map a).app r'' ≫ (γ r' r'').app r =
        (γ r₀ r'').app r ≫ ((H'.obj r).map a).app r'' := fun r {r₀ r'} a r'' =>
    hB.hom_ext (hH₁ r₀ r'') (hH'₁ r' r'')
      (fun r => ((H.obj r).map a).app r'' ≫ (γ r' r'').app r)
      (fun r => (γ r₀ r'').app r ≫ ((H'.obj r).map a).app r'')
      (fun b => by
        have e := congr_app ((H.map b).naturality a) r''
        have eγ := (γ r' r'').naturality b
        simp only [NatTrans.comp_app, Functor.flip_obj_map] at e eγ ⊢
        rw [← reassoc_of% e, eγ, Category.assoc])
      (fun b => by
        have e := congr_app ((H'.map b).naturality a) r''
        have eγ := (γ r₀ r'').naturality b
        simp only [NatTrans.comp_app, Functor.flip_obj_map] at e eγ ⊢
        rw [reassoc_of% eγ, Category.assoc, e])
      (fun m n => by
        simp only [hγ]
        exact congr_app ((α m n).naturality a) r'') r
  have n₃ : ∀ (r : R) r' {r₀ r'' : R''} (a : r₀ ⟶ r''),
      ((H.obj r).obj r').map a ≫ (γ r' r'').app r =
        (γ r' r₀).app r ≫ ((H'.obj r).obj r').map a := fun r r' {r₀ r''} a =>
    hB.hom_ext (hH₁ r' r₀) (hH'₁ r' r'')
      (fun r => ((H.obj r).obj r').map a ≫ (γ r' r'').app r)
      (fun r => (γ r' r₀).app r ≫ ((H'.obj r).obj r').map a)
      (fun b => by
        have e := ((H.map b).app r').naturality a
        have eγ := (γ r' r'').naturality b
        simp only [Functor.flip_obj_map] at eγ ⊢
        rw [← reassoc_of% e, eγ, Category.assoc])
      (fun b => by
        have e := ((H'.map b).app r').naturality a
        have eγ := (γ r' r₀).naturality b
        simp only [Functor.flip_obj_map] at eγ ⊢
        rw [reassoc_of% eγ, Category.assoc, e])
      (fun m n => by
        simp only [hγ]
        exact ((α m n).app r').naturality a) r
  refine ⟨{ app := fun r =>
              { app := fun r' =>
                  { app := fun r'' => (γ r' r'').app r
                    naturality := fun _ _ a => n₃ r r' a }
                naturality := fun _ _ a => NatTrans.ext (funext (n₂ r a)) }
            naturality := fun _ _ b => NatTrans.ext (funext fun r' => NatTrans.ext (funext
              fun r'' => (γ r' r'').naturality b)) },
    fun m n m' n' m'' n'' => ?_⟩
  exact (hγ _ _ m n).trans (hα m n m' n' m'' n'')

end Triple

section Simultaneous

variable {H H' : R ⥤ R' ⥤ R'' ⥤ L}
  (hH₁ : ∀ r' r'', IsCocontinuousLinear k ((H.flip.obj r').flip.obj r''))
  (hH₂ : ∀ r r'', IsCocontinuousLinear k ((H.obj r).flip.obj r''))
  (hH₃ : ∀ r r', IsCocontinuousLinear k ((H.obj r).obj r'))
  (hH'₁ : ∀ r' r'', IsCocontinuousLinear k ((H'.flip.obj r').flip.obj r''))
  (hH'₂ : ∀ r r'', IsCocontinuousLinear k ((H'.obj r).flip.obj r''))
  (hH'₃ : ∀ r r', IsCocontinuousLinear k ((H'.obj r).obj r'))

variable
  (t : ∀ m n m' n' m'' n'',
    ((H.obj (pureTensor B m n)).obj (pureTensor B' m' n')).obj (pureTensor B'' m'' n'') ⟶
    ((H'.obj (pureTensor B m n)).obj (pureTensor B' m' n')).obj (pureTensor B'' m'' n''))
  (l₁ : ∀ {m₀ m : M} (f : m₀ ⟶ m) n m' n' m'' n'',
    ((H.map ((B.toFunctor.map f).app n)).app _).app _ ≫ t m n m' n' m'' n'' =
      t m₀ n m' n' m'' n'' ≫ ((H'.map ((B.toFunctor.map f).app n)).app _).app _)
  (r₁ : ∀ m {n₀ n : N} (g : n₀ ⟶ n) m' n' m'' n'',
    ((H.map ((B.toFunctor.obj m).map g)).app _).app _ ≫ t m n m' n' m'' n'' =
      t m n₀ m' n' m'' n'' ≫ ((H'.map ((B.toFunctor.obj m).map g)).app _).app _)
  (l₂ : ∀ m n {m₀ m' : M'} (f : m₀ ⟶ m') n' m'' n'',
    ((H.obj _).map ((B'.toFunctor.map f).app n')).app _ ≫ t m n m' n' m'' n'' =
      t m n m₀ n' m'' n'' ≫ ((H'.obj _).map ((B'.toFunctor.map f).app n')).app _)
  (r₂ : ∀ m n m' {n₀ n' : N'} (g : n₀ ⟶ n') m'' n'',
    ((H.obj _).map ((B'.toFunctor.obj m').map g)).app _ ≫ t m n m' n' m'' n'' =
      t m n m' n₀ m'' n'' ≫ ((H'.obj _).map ((B'.toFunctor.obj m').map g)).app _)
  (l₃ : ∀ m n m' n' {m₀ m'' : M''} (f : m₀ ⟶ m'') n'',
    ((H.obj _).obj _).map ((B''.toFunctor.map f).app n'') ≫ t m n m' n' m'' n'' =
      t m n m' n' m₀ n'' ≫ ((H'.obj _).obj _).map ((B''.toFunctor.map f).app n''))
  (r₃ : ∀ m n m' n' m'' {n₀ n'' : N''} (g : n₀ ⟶ n''),
    ((H.obj _).obj _).map ((B''.toFunctor.obj m'').map g) ≫ t m n m' n' m'' n'' =
      t m n m' n' m'' n₀ ≫ ((H'.obj _).obj _).map ((B''.toFunctor.obj m'').map g))
  (hbal : ∀ m c n m' c' n' m'' c'' n'',
    map₃ H (B.balance m c n).hom (B'.balance m' c' n').hom (B''.balance m'' c'' n'').hom ≫
        t m (c ⊙ₗ n) m' (c' ⊙ₗ n') m'' (c'' ⊙ₗ n'') =
      t (m ⊙ᵣ c) n (m' ⊙ᵣ c') n' (m'' ⊙ᵣ c'') n'' ≫
        map₃ H' (B.balance m c n).hom (B'.balance m' c' n').hom (B''.balance m'' c'' n'').hom)

include l₁ r₁ l₂ r₂ l₃ r₃ hbal

omit [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L] hH₁ hH₂ hH₃ hH'₁ hH'₂ hH'₃ hB
  hB' hB'' in
/-- Commuting with the three balancings at once implies commuting with each of them. -/
theorem balancings_of_simultaneous :
    (∀ m d n m' n' m'' n'',
      ((H.map (B.balance m d n).hom).app _).app _ ≫ t m (d ⊙ₗ n) m' n' m'' n'' =
        t (m ⊙ᵣ d) n m' n' m'' n'' ≫ ((H'.map (B.balance m d n).hom).app _).app _) ∧
    (∀ m n m' d n' m'' n'',
      ((H.obj _).map (B'.balance m' d n').hom).app _ ≫ t m n m' (d ⊙ₗ n') m'' n'' =
        t m n (m' ⊙ᵣ d) n' m'' n'' ≫ ((H'.obj _).map (B'.balance m' d n').hom).app _) ∧
    ∀ m n m' n' m'' d n'',
      ((H.obj _).obj _).map (B''.balance m'' d n'').hom ≫ t m n m' n' m'' (d ⊙ₗ n'') =
        t m n m' n' (m'' ⊙ᵣ d) n'' ≫ ((H'.obj _).obj _).map (B''.balance m'' d n'').hom := by
  have nl : ∀ {m₀ m : M} (f : m₀ ⟶ m) n {m₀' m' : M'} (f' : m₀' ⟶ m') n' {m₀'' m'' : M''}
      (f'' : m₀'' ⟶ m'') n'',
      map₃ H ((B.toFunctor.map f).app n) ((B'.toFunctor.map f').app n')
          ((B''.toFunctor.map f'').app n'') ≫ t m n m' n' m'' n'' =
        t m₀ n m₀' n' m₀'' n'' ≫ map₃ H' ((B.toFunctor.map f).app n)
          ((B'.toFunctor.map f').app n') ((B''.toFunctor.map f'').app n'') := by
    intros
    simp only [map₃, Category.assoc, l₃]
    rw [reassoc_of% l₂, reassoc_of% l₁]
  have nr : ∀ m {n₀ n : N} (g : n₀ ⟶ n) m' {n₀' n' : N'} (g' : n₀' ⟶ n') m'' {n₀'' n'' : N''}
      (g'' : n₀'' ⟶ n''),
      map₃ H ((B.toFunctor.obj m).map g) ((B'.toFunctor.obj m').map g')
          ((B''.toFunctor.obj m'').map g'') ≫ t m n m' n' m'' n'' =
        t m n₀ m' n₀' m'' n₀'' ≫ map₃ H' ((B.toFunctor.obj m).map g)
          ((B'.toFunctor.obj m').map g') ((B''.toFunctor.obj m'').map g'') := by
    intros
    simp only [map₃, Category.assoc, r₃]
    rw [reassoc_of% r₂, reassoc_of% r₁]
  have u₁ : ∀ m n, (B.balance m (𝟙_ D) n).hom =
      (B.toFunctor.map (ρᵣ m).hom).app n ≫ (B.toFunctor.obj m).map (λₗ n).inv := fun m n => by
    rw [← B.triangle, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have u₂ : ∀ m n, (B'.balance m (𝟙_ D') n).hom =
      (B'.toFunctor.map (ρᵣ m).hom).app n ≫ (B'.toFunctor.obj m).map (λₗ n).inv := fun m n => by
    rw [← B'.triangle, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have u₃ : ∀ m n, (B''.balance m (𝟙_ D'') n).hom =
      (B''.toFunctor.map (ρᵣ m).hom).app n ≫ (B''.toFunctor.obj m).map (λₗ n).inv := fun m n => by
    rw [← B''.triangle, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨fun m d n m' n' m'' n'' => ?_, fun m n m' d n' m'' n'' => ?_,
    fun m n m' n' m'' d n'' => ?_⟩
  · have e := hbal m d n m' (𝟙_ D') n' m'' (𝟙_ D'') n''
    have e₁ := nl (𝟙 (m ⊙ᵣ d)) n (ρᵣ m' : m' ⊙ᵣ 𝟙_ D' ≅ m').hom n'
      (ρᵣ m'' : m'' ⊙ᵣ 𝟙_ D'' ≅ m'').hom n''
    have e₂ := nr m (𝟙 (d ⊙ₗ n)) m' (λₗ n' : 𝟙_ D' ⊙ₗ n' ≅ n').inv m''
      (λₗ n'' : 𝟙_ D'' ⊙ₗ n'' ≅ n'').inv
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at e₁
    rw [CategoryTheory.Functor.map_id] at e₂
    rw [u₂, u₃, map₃_factor_fst, map₃_factor_fst, Category.assoc, Category.assoc, e₂,
      ← reassoc_of% e₁, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at e
    exact e
  · have e := hbal m (𝟙_ D) n m' d n' m'' (𝟙_ D'') n''
    have e₁ := nl (ρᵣ m : m ⊙ᵣ 𝟙_ D ≅ m).hom n (𝟙 (m' ⊙ᵣ d)) n'
      (ρᵣ m'' : m'' ⊙ᵣ 𝟙_ D'' ≅ m'').hom n''
    have e₂ := nr m (λₗ n : 𝟙_ D ⊙ₗ n ≅ n).inv m' (𝟙 (d ⊙ₗ n')) m''
      (λₗ n'' : 𝟙_ D'' ⊙ₗ n'' ≅ n'').inv
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at e₁
    rw [CategoryTheory.Functor.map_id] at e₂
    rw [u₁, u₃, map₃_factor_snd, map₃_factor_snd, Category.assoc, Category.assoc, e₂,
      ← reassoc_of% e₁, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at e
    exact e
  · have e := hbal m (𝟙_ D) n m' (𝟙_ D') n' m'' d n''
    have e₁ := nl (ρᵣ m : m ⊙ᵣ 𝟙_ D ≅ m).hom n (ρᵣ m' : m' ⊙ᵣ 𝟙_ D' ≅ m').hom n'
      (𝟙 (m'' ⊙ᵣ d)) n''
    have e₂ := nr m (λₗ n : 𝟙_ D ⊙ₗ n ≅ n).inv m' (λₗ n' : 𝟙_ D' ⊙ₗ n' ≅ n').inv m''
      (𝟙 (d ⊙ₗ n''))
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at e₁
    rw [CategoryTheory.Functor.map_id] at e₂
    rw [u₁, u₂, map₃_factor_trd, map₃_factor_trd, Category.assoc, Category.assoc, e₂,
      ← reassoc_of% e₁, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at e
    exact e

include hB hB' hB'' hH₁ hH₂ hH₃ hH'₁ hH'₂ hH'₃

/-- A family on sextuples, natural in each object and commuting with the three balancings at
once, extends to a transformation of trifunctors. -/
theorem exists_tripleTrans_of_simultaneous : ∃ τ : H ⟶ H', ∀ m n m' n' m'' n'',
    ((τ.app (pureTensor B m n)).app (pureTensor B' m' n')).app (pureTensor B'' m'' n'') =
      t m n m' n' m'' n'' := by
  obtain ⟨b₁, b₂, b₃⟩ := balancings_of_simultaneous t l₁ r₁ l₂ r₂ l₃ r₃ hbal
  exact exists_tripleTrans hB hB' hB'' hH₁ hH₂ hH₃ hH'₁ hH'₂ hH'₃ t l₁ r₁ b₁ l₂ r₂ b₂ l₃ r₃ b₃

end Simultaneous

section Quadruple

variable {D₄ : Type u₁'''} [Category.{v} D₄] [MonoidalCategory D₄]
  {M₄ : Type u₂'''} [Category.{v} M₄] [Preadditive M₄] [Linear k M₄]
  [MonoidalRightAction D₄ M₄]
  {N₄ : Type u₃'''} [Category.{v} N₄] [Preadditive N₄] [Linear k N₄]
  [MonoidalLeftAction D₄ N₄]
  {R₄ : Type u} [Category.{v} R₄] [Preadditive R₄] [Linear k R₄]
  {B₄ : BalancedFunctor k D₄ M₄ N₄ R₄} (hB₄ : B₄.IsBalancedDeligneKellyProduct)
  {H H' : R ⥤ R' ⥤ R'' ⥤ R₄ ⥤ L}
  (hH₁ : ∀ b c d, IsCocontinuousLinear k (((H.flip.obj b).flip.obj c).flip.obj d))
  (hH₂ : ∀ a c d, IsCocontinuousLinear k (((H.obj a).flip.obj c).flip.obj d))
  (hH₃ : ∀ a b d, IsCocontinuousLinear k (((H.obj a).obj b).flip.obj d))
  (hH₄ : ∀ a b c, IsCocontinuousLinear k (((H.obj a).obj b).obj c))
  (hH'₁ : ∀ b c d, IsCocontinuousLinear k (((H'.flip.obj b).flip.obj c).flip.obj d))
  (hH'₂ : ∀ a c d, IsCocontinuousLinear k (((H'.obj a).flip.obj c).flip.obj d))
  (hH'₃ : ∀ a b d, IsCocontinuousLinear k (((H'.obj a).obj b).flip.obj d))
  (hH'₄ : ∀ a b c, IsCocontinuousLinear k (((H'.obj a).obj b).obj c))

include hB hB' hB'' hB₄ hH₁ hH₂ hH₃ hH₄ hH'₁ hH'₂ hH'₃ hH'₄

end Quadruple

end BraidedDualizability.BrTensModel
