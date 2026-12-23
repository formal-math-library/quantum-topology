import Canon.TensorCat.BraidedGroupAction
import Canon.TensorCat.GroupAction.Sanity
import Canon.Lemmas.TensorCat.PointedSkelBraided
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Tests for braided actions of a group on a braided category

`TensorCat.GroupAction.IsBraided T` says that every functor `T_g` of the action `T` on a
braided monoidal category takes braidings to braidings.

* The predicate says that each `T_g`, with its tensor structure, is a braided functor of
  Mathlib (`isBraided_iff_exists_braided`); the unit element always acts by a braided functor
  (`map_braiding_one`), and the elements acting by braided functors are closed under products
  (`map_braiding_mul`).
* Examples: the trivial action and the actions by identity functors twisted by a cocycle, on
  any braided category, among them the toric code, a braided fusion category; the action of
  automorphisms of a commutative monoid `A` on the simple objects of the pointed category of
  `A` with the braiding of a bicharacter `c`, exactly when they preserve `c`; the identity
  functor of that category with the tensor structures given by bimultiplicative maps, exactly
  when these are symmetric.
* Non-examples: the exchange of the two factors of `ℤ/2 × ℤ/2` for the braiding of the toric
  code, and the identity functor with the tensor structure given by the sign of the toric code,
  for every braiding given by a bicharacter.
-/

namespace TensorCat

namespace GroupAction

universe w w' v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal groupCohomology

/-! ### The predicate and braided functors -/

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A functor with a tensor structure that is the tensor structure of a braided structure, in
the sense of Mathlib, takes braidings to braidings up to its tensor structure. -/
theorem map_braiding_of_exists_braided (F : C ⥤ C) [m : F.Monoidal]
    (h : ∃ b : F.Braided, b.toMonoidal = m) (X Y : C) :
    F.map (β_ X Y).hom = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  obtain ⟨b, rfl⟩ := h
  exact F.map_braiding X Y

/-- An action is braided exactly when each functor `T_g` carries a braided structure, in the
sense of Mathlib, whose tensor structure is that of the action. -/
theorem isBraided_iff_exists_braided (T : GroupAction G C) :
    T.IsBraided ↔ ∀ g : G, ∃ b : (T.F g).Braided, b.toMonoidal = T.monoidal g := by
  constructor
  · intro h g
    exact ⟨{ T.monoidal g with
      braided := fun X Y => by rw [h g X Y, Functor.Monoidal.μ_δ_assoc] }, rfl⟩
  · intro h g X Y
    exact map_braiding_of_exists_braided (T.F g) (h g) X Y

/-- An action is braided exactly when the tensor structure of each `T_g` intertwines the
braiding of the images with the image of the braiding. -/
theorem isBraided_iff_μ_comp (T : GroupAction G C) :
    T.IsBraided ↔ ∀ (g : G) (X Y : C),
      μ (T.F g) X Y ≫ (T.F g).map (β_ X Y).hom =
        (β_ ((T.F g).obj X) ((T.F g).obj Y)).hom ≫ μ (T.F g) Y X := by
  constructor
  · intro h g X Y
    rw [h g X Y, Functor.Monoidal.μ_δ_assoc]
  · intro h g X Y
    rw [← h g X Y, Functor.Monoidal.δ_μ_assoc]

/-- The unit element of the group acts by a braided functor, for every action. -/
theorem map_braiding_one (T : GroupAction G C) (X Y : C) :
    (T.F 1).map (β_ X Y).hom =
      δ (T.F 1) X Y ≫ (β_ ((T.F 1).obj X) ((T.F 1).obj Y)).hom ≫ μ (T.F 1) Y X := by
  have : NatTrans.IsMonoidal T.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal T.unitIso.inv)
  let b : (T.F 1).LaxBraided := Functor.LaxBraided.ofNatIso T.unitIso.symm
  have h := b.braided X Y
  rw [← h, Functor.Monoidal.δ_μ_assoc]

/-- If `g` and `h` act by braided functors, so does `g * h`: the elements of the group that
act by braided functors are closed under products. -/
theorem map_braiding_mul (T : GroupAction G C) {g h : G}
    (hg : ∀ X Y : C, (T.F g).map (β_ X Y).hom =
      δ (T.F g) X Y ≫ (β_ ((T.F g).obj X) ((T.F g).obj Y)).hom ≫ μ (T.F g) Y X)
    (hh : ∀ X Y : C, (T.F h).map (β_ X Y).hom =
      δ (T.F h) X Y ≫ (β_ ((T.F h).obj X) ((T.F h).obj Y)).hom ≫ μ (T.F h) Y X)
    (X Y : C) :
    (T.F (g * h)).map (β_ X Y).hom =
      δ (T.F (g * h)) X Y ≫
        (β_ ((T.F (g * h)).obj X) ((T.F (g * h)).obj Y)).hom ≫ μ (T.F (g * h)) Y X := by
  let bg : (T.F g).LaxBraided :=
    { (T.monoidal g).toLaxMonoidal with
      braided := fun X Y => by rw [hg X Y, Functor.Monoidal.μ_δ_assoc] }
  let bh : (T.F h).LaxBraided :=
    { (T.monoidal h).toLaxMonoidal with
      braided := fun X Y => by rw [hh X Y, Functor.Monoidal.μ_δ_assoc] }
  have hγ : NatTrans.IsMonoidal (T.γ g h).hom := T.γ_monoidal g h
  let b : (T.F (g * h)).LaxBraided := Functor.LaxBraided.ofNatIso (T.γ g h)
  have h := b.braided X Y
  rw [← h, Functor.Monoidal.δ_μ_assoc]

/-- An action of the trivial group is braided. -/
theorem isBraided_of_subsingleton [Subsingleton G] (T : GroupAction G C) : T.IsBraided := by
  intro g X Y
  obtain rfl : g = 1 := Subsingleton.elim _ _
  exact map_braiding_one T X Y

end General

/-! ### Actions by identity functors -/

section Identity

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The trivial action of a group on a braided category is braided. -/
theorem trivial_isBraided : (trivial G C).IsBraided :=
  (isBraided_iff_exists_braided _).2 fun _ => ⟨inferInstanceAs (𝟭 C).Braided, rfl⟩

variable {G C}

/-- The action by identity functors whose composition isomorphisms are given by a cocycle of
monoidal automorphisms of the identity functor is braided. -/
theorem ofCocycle_isBraided (c : G → G → (𝟭 C ≅ 𝟭 C))
    (hc : ∀ g h, NatTrans.IsMonoidal (c g h).hom)
    (h : ∀ g h k, c g h ≪≫ c (g * h) k = c h k ≪≫ c g (h * k)) :
    (ofCocycle c hc h).IsBraided :=
  (isBraided_iff_exists_braided _).2 fun _ => ⟨inferInstanceAs (𝟭 C).Braided, rfl⟩

/-- The action of the group with two elements by identity functors, twisted by a monoidal
automorphism of the identity functor, is braided. -/
theorem twist_isBraided (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom) :
    (twist z hz).IsBraided :=
  ofCocycle_isBraided _ _ _

/-- An example of the source's kind: the toric code is a braided fusion category, and the
actions of the group with two elements on it by identity functors, twisted by a monoidal
automorphism of the identity functor, are braided. -/
theorem toric_isFusion_and_twist_isBraided
    (z : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))) ≅
      𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))))
    (hz : NatTrans.IsMonoidal z.hom) :
    IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))) ∧
      (twist z hz).IsBraided :=
  ⟨inferInstance, twist_isBraided z hz⟩

end Identity

/-! ### Actions on the simple objects of a pointed braided category -/

section Skeleton

variable {k : Type w} [Field k] {A : Type u} [CommMonoid A] {G : Type w'} [Group G]
  (c : A → A → kˣ) (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b)

/-- On the skeletal pointed category of `A` with the braiding of a bimultiplicative map `c`, the
action of `G` through automorphisms of `A` is braided exactly when these automorphisms preserve
`c`. -/
theorem action_isBraided_iff (Φ : G →* MulAut A) :
    letI := PointedSkel.braidedOfBichar c hc₁ hc₂
    (PointedSkel.action k Φ).IsBraided ↔ ∀ g a b, c (Φ g a) (Φ g b) = c a b := by
  let _ := PointedSkel.braidedOfBichar c hc₁ hc₂
  constructor
  · intro h g a b
    have h1 := congrArg (fun f => f.1) (h g ⟨a⟩ ⟨b⟩)
    simp [PointedSkel.braidedOfBichar_hom_val] at h1
    exact Units.ext h1.symm
  · intro h g X Y
    apply PointedSkel.hom_ext
    simp [PointedSkel.braidedOfBichar_hom_val, h]

/-- On the skeletal pointed category of `A` with the braiding of a bimultiplicative map `c`, the
action by identity functors with the tensor structures given by bimultiplicative maps `m g` is
braided exactly when every `m g` is symmetric, whatever `c` is. -/
theorem twistAction_isBraided_iff (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b) :
    letI := PointedSkel.braidedOfBichar c hc₁ hc₂
    (PointedSkel.twistAction k m hm₁ hm₂ hm₃).IsBraided ↔ ∀ g a b, m g a b = m g b a := by
  let _ := PointedSkel.braidedOfBichar c hc₁ hc₂
  constructor
  · intro h g a b
    have h1 := congrArg (fun f => f.1) (h g ⟨a⟩ ⟨b⟩)
    simp [PointedSkel.braidedOfBichar_hom_val] at h1
    have h2 : c a b = (m g a b)⁻¹ * (c a b * m g b a) := Units.ext (by simpa using h1)
    have h3 : c a b * m g a b = c a b * m g b a := by
      calc c a b * m g a b = ((m g a b)⁻¹ * (c a b * m g b a)) * m g a b := by rw [← h2]
        _ = c a b * m g b a := by rw [mul_comm, mul_inv_cancel_left]
    exact mul_left_cancel h3
  · intro h g X Y
    apply PointedSkel.hom_ext
    simp only [PointedSkel.twistAction_F_map_val, PointedSkel.braidedOfBichar_hom_val,
      PointedSkel.comp_val, PointedSkel.twistAction_δ_val, PointedSkel.twistAction_μ_val,
      PointedSkel.twistAction_F_obj_as, h g Y.as X.as, Units.val_inv_eq_inv_val]
    rw [mul_comm (c X.as Y.as : k), ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

end Skeleton

section SkeletonExamples

variable (k : Type w) [Field k]

/-- For every braiding of the simple objects of the pointed category of the group with two
elements given by a bicharacter, the action of that group by identity functors with the tensor
structure of the sign `-1` on the pair of non-trivial objects is braided. -/
theorem signTwist_isBraided (c : ℤˣ → ℤˣ → kˣ)
    (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b) :
    letI := PointedSkel.braidedOfBichar c hc₁ hc₂
    (PointedSkel.twistAction k (PointedSkel.signTwist k) (PointedSkel.signTwist_mul_right k)
      (PointedSkel.signTwist_mul_left k) (PointedSkel.signTwist_mul_group k)).IsBraided :=
  (twistAction_isBraided_iff c hc₁ hc₂ _ _ _ _).2 fun g a b => PointedSkel.signTwist_symm k g a b

/-- A tensor autoequivalence that is braided for no braiding: the action of the group with two
elements on the simple objects of the pointed category of `ℤ/2 × ℤ/2` by identity functors,
with the tensor structure of the sign of the toric code, is not braided, for any braiding given
by a bicharacter. -/
theorem not_isBraided_toricTwist [CharZero k] (c : ℤˣ × ℤˣ → ℤˣ × ℤˣ → kˣ)
    (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b) :
    letI := PointedSkel.braidedOfBichar c hc₁ hc₂
    ¬ (PointedSkel.twistAction k (PointedSkel.toricTwist k) (PointedSkel.toricTwist_mul_right k)
      (PointedSkel.toricTwist_mul_left k) (PointedSkel.toricTwist_mul_group k)).IsBraided := by
  intro h
  have h1 := (twistAction_isBraided_iff c hc₁ hc₂ _ _ _ _).1 h (-1) (-1, 1) (1, -1)
  have h2 := congrArg (fun u : kˣ => (u : k)) h1
  simp only [PointedSkel.toricTwist_neg_one_e_m, PointedSkel.toricTwist_neg_one_m_e] at h2
  norm_num at h2

/-- With the braiding of the toric code on the simple objects of the pointed category of
`ℤ/2 × ℤ/2`, the action of the automorphisms of the group is not braided: the exchange of the
two factors does not preserve the braiding. -/
theorem not_isBraided_action_toric [CharZero k] :
    letI := PointedSkel.braidedOfBichar (PointedSkel.toricBichar k)
      (PointedSkel.toricBichar_mul_right k) (PointedSkel.toricBichar_mul_left k)
    ¬ (PointedSkel.action k (MonoidHom.id (MulAut (ℤˣ × ℤˣ)))).IsBraided := by
  intro h
  have h1 : PointedSkel.toricBichar k (1, -1) (-1, 1) =
      PointedSkel.toricBichar k (-1, 1) (1, -1) :=
    (action_isBraided_iff _ (PointedSkel.toricBichar_mul_right k)
      (PointedSkel.toricBichar_mul_left k) _).1 h MulEquiv.prodComm (-1, 1) (1, -1)
  have h2 := congrArg (fun u : kˣ => (u : k)) h1
  simp only [PointedSkel.toricBichar_m_e, PointedSkel.toricBichar_e_m] at h2
  norm_num at h2

/-- With the trivial braiding on the simple objects of the pointed category of a commutative
monoid, the action of the automorphisms of the monoid is braided. -/
theorem isBraided_action_one (A : Type u) [CommMonoid A] :
    letI := PointedSkel.braidedOfBichar (k := k) (fun _ _ : A => 1)
      (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => (mul_one 1).symm)
    (PointedSkel.action k (MonoidHom.id (MulAut A))).IsBraided :=
  (action_isBraided_iff _ _ _ _).2 fun _ _ _ => rfl

/-- The trivial action of the group with two elements on the simple objects of the pointed
category of `ℤ/2 × ℤ/2` over the rational numbers, with the braiding of the toric code, is
braided. -/
theorem trivial_toric_isBraided :
    letI := PointedSkel.braidedOfBichar (PointedSkel.toricBichar ℚ)
      (PointedSkel.toricBichar_mul_right ℚ) (PointedSkel.toricBichar_mul_left ℚ)
    (trivial ℤˣ (PointedSkel ℚ (ℤˣ × ℤˣ))).IsBraided :=
  let _ := PointedSkel.braidedOfBichar (PointedSkel.toricBichar ℚ)
    (PointedSkel.toricBichar_mul_right ℚ) (PointedSkel.toricBichar_mul_left ℚ)
  trivial_isBraided _ _

/-- Over the rational numbers and for the trivial braiding of the simple objects of the pointed
category of `ℤ/2 × ℤ/2`, the action of the group with two elements by identity functors with
the tensor structure of the sign of the toric code is not braided. -/
theorem not_isBraided_toricTwist_one :
    letI := PointedSkel.braidedOfBichar (k := ℚ) (fun _ _ : ℤˣ × ℤˣ => 1)
      (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => (mul_one 1).symm)
    ¬ (PointedSkel.twistAction ℚ (PointedSkel.toricTwist ℚ)
      (PointedSkel.toricTwist_mul_right ℚ) (PointedSkel.toricTwist_mul_left ℚ)
      (PointedSkel.toricTwist_mul_group ℚ)).IsBraided :=
  not_isBraided_toricTwist ℚ _ _ _

end SkeletonExamples

end GroupAction

end TensorCat
