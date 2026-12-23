import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SystemHom

/-!
# Tests of the complex of the maps between two complexes of Weil sheaves

* The sections over the level `i` and a scheme `p` are the natural families of maps from `K` to `L`,
  over the levels up to `i` and the schemes over `p`.
* The restriction maps restrict the families.
* The differential is that of families of maps between complexes.
* The Frobenius isomorphism conjugates the families with those of `K` and `L`.
* Maps of `K` and `L` compose with the families.
-/

noncomputable section

namespace WebsterWilliamson.Weil.homSystem.Sanity

open CategoryTheory Opposite QuotientStack CochainComplex.HomComplex LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The sections of a Weil sheaf in a level over a scheme. -/
abbrev sections (V : WeilSystem S F R) (i : ℕ) (p : LisseEtale S F) : ModuleCat.{0} R :=
  (V.obj.a.obj (op i)).obj.obj (op p)

/-- The restriction of sections to a lower level and a scheme over `p`. -/
def restriction (V : WeilSystem S F R) {i j : ℕ} (h : j ≤ i) {p q : LisseEtale S F} (f : q ⟶ p) :
    sections V i p →ₗ[R] sections V j q :=
  ((V.obj.a.map (homOfLE h).op).hom.app (op p) ≫ (V.obj.a.obj (op j)).obj.map f.op).hom

/-- The Frobenius isomorphism of a Weil sheaf, on the sections. -/
def frobenius (V : WeilSystem S F R) (i : ℕ) (p : LisseEtale S F) :
    sections V i ((conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj p) →ₗ[R]
      sections V i p :=
  ((V.obj.str.app (op i)).hom.app (op p)).hom

/-- A map of Weil sheaves, on the sections. -/
def sectionsMap {V W : WeilSystem S F R} (f : V ⟶ W) (i : ℕ) (p : LisseEtale S F) :
    sections V i p →ₗ[R] sections W i p :=
  ((f.hom.f.app (op i)).hom.app (op p)).hom

/-- The restriction of a complex of Weil sheaves to the levels up to `i` and schemes over `p`. -/
abbrev restricted (K : CochainComplex (WeilSystem S F R) ℤ) (i : ℕ) (p : LisseEtale S F) :
    CochainComplex ((Over (i, p))ᵒᵖ ⥤ ModuleCat.{0} R) ℤ :=
  restrictedComplex (((toSheaf S F R).mapHomologicalComplex _).obj K) (i, p)

variable {K K' L L' : CochainComplex (WeilSystem S F R) ℤ} {n m a b : ℤ} {i j : ℕ}
  {p q : LisseEtale S F}

/-- The family of maps between the restrictions that belongs to a section. -/
def sectionEquiv : sections (((homSystem S F R).obj (op K, L)).X n) i p ≃ₗ[R]
    Cochain (restricted K i p) (restricted L i p) n :=
  Shrink.linearEquiv R (Cochain (restricted K i p) (restricted L i p) n)

/-- The map from `K` to `L` in a lower level over a scheme over `p` that belongs to a section. -/
def component (z : sections (((homSystem S F R).obj (op K, L)).X n) i p) (h : a + n = b)
    (hj : j ≤ i) (f : q ⟶ p) : sections (K.X a) j q →ₗ[R] sections (L.X b) j q :=
  restrictedApp (K := ((toSheaf S F R).obj (K.X a)).obj) (L := ((toSheaf S F R).obj (L.X b)).obj)
    ((sectionEquiv z).v a b h) (Prod.mkHom (homOfLE hj) f)

/-- The sections of degree `n` over the level `i` and the scheme `p` are the natural families of
maps of degree `n` from `K` to `L`, over the levels up to `i` and the schemes over `p`. -/
theorem existsUnique_section
    (φ : ∀ {a b : ℤ} (_ : a + n = b) {j : ℕ} (_ : j ≤ i) {q : LisseEtale S F} (_ : q ⟶ p),
      sections (K.X a) j q →ₗ[R] sections (L.X b) j q)
    (hφ : ∀ {a b : ℤ} (h : a + n = b) {j j' : ℕ} (hj : j ≤ i) (hj' : j' ≤ j) {q q' : LisseEtale S F}
      (f : q ⟶ p) (g : q' ⟶ q) (x), φ h (hj'.trans hj) (g ≫ f) (restriction (K.X a) hj' g x) =
        restriction (L.X b) hj' g (φ h hj f x)) :
    ∃! z : sections (((homSystem S F R).obj (op K, L)).X n) i p,
      ∀ {a b : ℤ} (h : a + n = b) {j : ℕ} (hj : j ≤ i) {q : LisseEtale S F} (f : q ⟶ p),
        component z h hj f = φ h hj f := by
  let ζ : Cochain (restricted K i p) (restricted L i p) n := fun t ↦
    { app W := ModuleCat.ofHom (φ t.hpq (leOfHom W.unop.hom.1) W.unop.hom.2)
      naturality V W f := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        have e := hφ t.hpq (leOfHom V.unop.hom.1) (leOfHom f.unop.left.1) V.unop.hom.2
          f.unop.left.2 x
        rw [show f.unop.left.2 ≫ V.unop.hom.2 = W.unop.hom.2 from congrArg Prod.snd (Over.w f.unop)]
          at e
        exact e) }
  refine ⟨sectionEquiv.symm ζ, fun {a b} h {j} hj {q} f ↦ ?_, fun z hz ↦ ?_⟩
  · unfold component
    rw [sectionEquiv.apply_symm_apply]
    rfl
  · exact sectionEquiv.eq_symm_apply.2 (funext fun t ↦ NatTrans.ext (funext fun W ↦
      ModuleCat.hom_ext (hz t.hpq (leOfHom W.unop.hom.1) W.unop.hom.2)))

/-- The restriction of a section to a lower level and a scheme over `p`. -/
theorem component_restriction (z : sections (((homSystem S F R).obj (op K, L)).X n) i p)
    (h : a + n = b) {i' : ℕ} (hi : i' ≤ i) {p' : LisseEtale S F} (g : p' ⟶ p) (hj : j ≤ i')
    (f : q ⟶ p') : component (restriction _ hi g z) h hj f =
      component z h (hj.trans hi) (f ≫ g) := by
  have e : sectionEquiv (restriction _ hi g z) = restrictCochain (Prod.mkHom (𝟙 i') g)
      (restrictCochain (Prod.mkHom (homOfLE hi) (𝟙 p)) (sectionEquiv z)) :=
    ((Shrink.linearEquiv R _).apply_symm_apply _).trans
      (congrArg (restrictCochain _) ((Shrink.linearEquiv R _).apply_symm_apply _))
  unfold component
  rw [e]
  exact congrArg (restrictedApp (K := ((toSheaf S F R).obj (K.X a)).obj)
    (L := ((toSheaf S F R).obj (L.X b)).obj) ((sectionEquiv z).v a b h))
      (Prod.hom_ext rfl (Category.comp_id _))

/-- The differential of `Hom(K, L)` is that of the families of maps between two complexes. -/
theorem component_d (z : sections (((homSystem S F R).obj (op K, L)).X n) i p) (hn : n + 1 = m)
    (h : a + m = b) {a' b' : ℤ} (ha : a + 1 = a') (hb : b' + 1 = b) (hj : j ≤ i) (f : q ⟶ p) (x) :
    component (sectionsMap (((homSystem S F R).obj (op K, L)).d n m) i p z) h hj f x =
      sectionsMap (L.d b' b) j q (component z (by lia) hj f x) +
        m.negOnePow • component z (by lia) hj f (sectionsMap (K.d a a') j q x) := by
  have e : sectionEquiv (sectionsMap (((homSystem S F R).obj (op K, L)).d n m) i p z) =
      δ n m (sectionEquiv z) :=
    (Shrink.linearEquiv R _).apply_symm_apply _
  unfold component
  rw [e, δ_v n m hn _ a b h b' a' (by lia) (by lia)]
  rfl

/-- Maps of complexes compose with the families of maps. -/
theorem component_map (f : K' ⟶ K) (g : L ⟶ L')
    (z : sections (((homSystem S F R).obj (op K, L)).X n) i p) (h : a + n = b) (hj : j ≤ i)
    (u : q ⟶ p) (x) :
    component (sectionsMap (((homSystem S F R).map (f.op, g)).f n) i p z) h hj u x =
      sectionsMap (g.f b) j q (component z h hj u (sectionsMap (f.f a) j q x)) := by
  let f' := restrictedMap (((toSheaf S F R).mapHomologicalComplex _).map f) (i, p)
  let g' := restrictedMap (((toSheaf S F R).mapHomologicalComplex _).map g) (i, p)
  have e : sectionEquiv (sectionsMap (((homSystem S F R).map (f.op, g)).f n) i p z) =
      cochainMap R f' g' n (sectionEquiv z) :=
    (Shrink.linearEquiv R _).apply_symm_apply _
  unfold component
  rw [e, cochainMap_v]
  rfl

/-- The inverse image of the restriction under the Frobenius automorphism. -/
abbrev pulledBack (K : CochainComplex (WeilSystem S F R) ℤ) (i : ℕ) (p : LisseEtale S F) :
    CochainComplex ((Over (i, p))ᵒᵖ ⥤ ModuleCat.{0} R) ℤ :=
  restrictedComplex (((pairPullback S F R).mapHomologicalComplex _).obj
    (((toSheaf S F R).mapHomologicalComplex _).obj K)) (i, p)

/-- The Frobenius isomorphism of `Hom(K, L)` conjugates with those of `K` and `L`. -/
theorem component_frobenius (z : sections (((homSystem S F R).obj (op K, L)).X n) i
      ((conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj p)) (h : a + n = b)
    (hj : j ≤ i) (f : q ⟶ p) (x) :
    component (frobenius _ i p z) h hj f (frobenius (K.X a) j q x) =
      frobenius (L.X b) j q (component z h hj ((conj _).map f) x) := by
  let z₁ : Cochain (pulledBack K i p) (pulledBack L i p) n :=
    pullCochain (pairConj S F) (i, p) (sectionEquiv z)
  let φ := restrictedMap ((complexFrobenius S F R).inv.app K) (i, p)
  let ψ := restrictedMap ((complexFrobenius S F R).hom.app L) (i, p)
  have e₁ : sectionEquiv (frobenius _ i p z) = cochainMap R φ ψ n z₁ :=
    ((Shrink.linearEquiv R _).apply_symm_apply _).trans (congrArg (cochainMap R φ ψ n)
      ((Shrink.linearEquiv R (Cochain (pulledBack K i p) _ n)).apply_symm_apply z₁))
  have e₂ : ((sheafFrobenius S F R).inv.app (K.X a)).hom.app (op (j, q))
      (frobenius (K.X a) j q x) = x :=
    ConcreteCategory.congr_hom
      congr(($((sheafFrobenius S F R).hom_inv_id_app (K.X a))).hom.app (op (j, q))) x
  unfold component
  rw [e₁, cochainMap_v]
  exact congrArg (fun y ↦ frobenius (L.X b) j q (component z h hj ((conj _).map f) y)) e₂

end WebsterWilliamson.Weil.homSystem.Sanity

end
