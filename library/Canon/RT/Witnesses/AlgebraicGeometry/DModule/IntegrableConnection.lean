import Canon.AlgebraicGeometry.DModule.IntegrableConnection
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.DualNumber

noncomputable section

open CategoryTheory Function AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.DModule.IntegrableConnection

/-- `GL₂` as a group functor on commutative `ℚ`-algebras, `S ↦ GL₂(S)`. -/
def gl2Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj S := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) S)
  map f := GrpCat.ofHom (Units.map (f.hom.toRingHom.mapMatrix :
    Matrix (Fin 2) (Fin 2) _ →+* Matrix (Fin 2) (Fin 2) _).toMonoidHom)
  map_id S := by
    ext g i j
    rfl
  map_comp f g := by
    ext x i j
    rfl

/-- A point of `gl2Functor` as an invertible matrix. -/
abbrev toGL {S : CommAlgCat.{0} ℚ} (g : gl2Functor.obj S) : Matrix.GeneralLinearGroup (Fin 2) S :=
  g

/-- The underlying matrix of `(GL₂ f) g` is `g.map f`. -/
theorem gl2Functor_map_val {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T) (g : gl2Functor.obj S) :
    (toGL ((gl2Functor.map f).hom g) : Matrix (Fin 2) (Fin 2) T) =
      (toGL g : Matrix (Fin 2) (Fin 2) S).map f.hom := rfl

/-- The inverse matrix of `(GL₂ f) g` is `g⁻¹.map f`. -/
theorem gl2Functor_map_inv {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T) (g : gl2Functor.obj S) :
    Units.val ((toGL ((gl2Functor.map f).hom g))⁻¹) =
      (Units.val ((toGL g)⁻¹)).map f.hom := rfl

/-- Faithfully flat descent of elements: `S → T ⇉ T ⊗_S T` is an equaliser. -/
theorem exists_eq_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (t : T)
    (ht : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ → g₁.hom t = g₂.hom t) :
    ∃ s, f.hom s = t := by
  let _ : Algebra S T := (f.hom : S →+* T).toAlgebra
  have : Module.FaithfullyFlat S T := hf
  have : IsScalarTower ℚ S T := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  let gl : T →ₐ[ℚ] TensorProduct S T T :=
    (Algebra.TensorProduct.includeLeft : T →ₐ[S] TensorProduct S T T).restrictScalars ℚ
  let gr : T →ₐ[ℚ] TensorProduct S T T :=
    (Algebra.TensorProduct.includeRight : T →ₐ[S] TensorProduct S T T).restrictScalars ℚ
  have key := ht (CommAlgCat.of ℚ (TensorProduct S T T)) (CommAlgCat.ofHom gl)
    (CommAlgCat.ofHom gr) (CommAlgCat.hom_ext (AlgHom.ext fun s => by
      change TensorProduct.tmul S (f.hom s) (1 : T) = TensorProduct.tmul S (1 : T) (f.hom s)
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := S) s).trans rfl))
  obtain ⟨s, hs⟩ := ((Algebra.IsEffective.of_faithfullyFlat S T) t).1
    ((Algebra.TensorProduct.includeLeftSubRight_apply (R := S) t).trans (sub_eq_zero.2 key))
  exact ⟨s, hs⟩

/-- Faithfully flat descent of `2 × 2` matrices. -/
theorem exists_matrix_eq_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (m : Matrix (Fin 2) (Fin 2) T)
    (hm : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      m.map g₁.hom = m.map g₂.hom) :
    ∃ M : Matrix (Fin 2) (Fin 2) S, M.map f.hom = m := by
  have h : ∀ i j, ∃ s, f.hom s = m i j := fun i j => exists_eq_of_faithfullyFlat f hf _
    fun T' g₁ g₂ e => congrFun (congrFun (hm T' g₁ g₂ e) i) j
  choose M hM using h
  exact ⟨Matrix.of M, Matrix.ext hM⟩

/-- `M ↦ M.map f` is injective for `f` faithfully flat. -/
theorem map_injective_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) :
    Injective fun M : Matrix (Fin 2) (Fin 2) S => M.map f.hom := fun _ _ h =>
  Matrix.ext fun i j => hf.injective (congrFun (congrFun h i) j)

/-- `GL₂` is an fpqc sheaf: faithfully flat descent (the equaliser property). -/
theorem gl2_descent {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (g : gl2Functor.obj T)
    (hc : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      (gl2Functor.map g₁).hom g = (gl2Functor.map g₂).hom g) :
    ∃! g₀ : gl2Functor.obj S, (gl2Functor.map f).hom g₀ = g := by
  have hinj := map_injective_of_faithfullyFlat f hf
  obtain ⟨M, hM⟩ := exists_matrix_eq_of_faithfullyFlat f hf
    (toGL g : Matrix (Fin 2) (Fin 2) T)
    fun T' g₁ g₂ e => congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T' =>
      (u : Matrix (Fin 2) (Fin 2) T')) (hc T' g₁ g₂ e)
  obtain ⟨N, hN⟩ := exists_matrix_eq_of_faithfullyFlat f hf
    (Units.val ((toGL g)⁻¹))
    fun T' g₁ g₂ e => congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T' =>
      ((u⁻¹ : Matrix.GeneralLinearGroup (Fin 2) T') : Matrix (Fin 2) (Fin 2) T')) (hc T' g₁ g₂ e)
  have hMN : M * N = 1 := hinj (by
    simp only [Matrix.map_mul, hM, hN, Matrix.map_one, map_zero, map_one]
    exact (toGL g).mul_inv)
  have hNM : N * M = 1 := hinj (by
    simp only [Matrix.map_mul, hM, hN, Matrix.map_one, map_zero, map_one]
    exact (toGL g).inv_mul)
  refine ⟨(⟨M, N, hMN, hNM⟩ : Matrix.GeneralLinearGroup (Fin 2) S), Units.ext hM, ?_⟩
  intro g' hg'
  refine Units.ext (hinj ?_)
  exact (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T =>
    (u : Matrix (Fin 2) (Fin 2) T)) hg').trans hM.symm

/-- `GL₂(0)` is trivial. -/
theorem gl2_subsingleton (S : CommAlgCat.{0} ℚ) [Subsingleton S] :
    Subsingleton (gl2Functor.obj S) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)⟩

/-- `GL₂(S₁ × S₂) = GL₂(S₁) × GL₂(S₂)`. -/
theorem gl2_prod (S₁ S₂ : CommAlgCat.{0} ℚ) (a : gl2Functor.obj S₁) (b : gl2Functor.obj S₂) :
    ∃! c : gl2Functor.obj (CommAlgCat.of ℚ (S₁ × S₂)),
      (gl2Functor.map (CommAlgCat.ofHom (AlgHom.fst ℚ S₁ S₂))).hom c = a ∧
      (gl2Functor.map (CommAlgCat.ofHom (AlgHom.snd ℚ S₁ S₂))).hom c = b := by
  let a' : Matrix.GeneralLinearGroup (Fin 2) S₁ := a
  let b' : Matrix.GeneralLinearGroup (Fin 2) S₂ := b
  have hj : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂), M.map Prod.fst = N.map Prod.fst →
      M.map Prod.snd = N.map Prod.snd → M = N := fun _ _ h₁ h₂ =>
    Matrix.ext fun i j => Prod.ext (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)
  let v : Matrix (Fin 2) (Fin 2) (S₁ × S₂) := Matrix.of fun i j => ((a' : Matrix _ _ S₁) i j,
    (b' : Matrix _ _ S₂) i j)
  let w : Matrix (Fin 2) (Fin 2) (S₁ × S₂) := Matrix.of fun i j =>
    (((a'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) S₁) : Matrix _ _ S₁) i j,
      ((b'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) S₂) : Matrix _ _ S₂) i j)
  have hfst : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂),
      (M * N).map Prod.fst = M.map Prod.fst * N.map Prod.fst :=
    fun _ _ => Matrix.map_mul (f := RingHom.fst S₁ S₂)
  have hsnd : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂),
      (M * N).map Prod.snd = M.map Prod.snd * N.map Prod.snd :=
    fun _ _ => Matrix.map_mul (f := RingHom.snd S₁ S₂)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (S₁ × S₂)).map Prod.fst = 1 :=
    Matrix.map_one _ rfl rfl
  have h2 : (1 : Matrix (Fin 2) (Fin 2) (S₁ × S₂)).map Prod.snd = 1 :=
    Matrix.map_one _ rfl rfl
  have hvw : v * w = 1 := hj _ _ (by rw [hfst, h1]; exact a'.mul_inv)
    (by rw [hsnd, h2]; exact b'.mul_inv)
  have hwv : w * v = 1 := hj _ _ (by rw [hfst, h1]; exact a'.inv_mul)
    (by rw [hsnd, h2]; exact b'.inv_mul)
  refine ⟨(⟨v, w, hvw, hwv⟩ : Matrix.GeneralLinearGroup (Fin 2) (S₁ × S₂)),
    ⟨Units.ext rfl, Units.ext rfl⟩, ?_⟩
  rintro c ⟨hc₁, hc₂⟩
  exact Units.ext (hj _ _ (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) S₁ =>
    (u : Matrix (Fin 2) (Fin 2) S₁)) hc₁)
    (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) S₂ =>
    (u : Matrix (Fin 2) (Fin 2) S₂)) hc₂))

/-- The trivial `GL₂`-torsor `GL₂ × Y → Y` over a prestack `Y` (left multiplication);
over a de Rham prestack it is the trivial local system (trivial bundle, connection `d`). -/
def gl2TrivialTorsor (Y : CommAlgCat.{0} ℚ ⥤ Type) : PrestackTorsor gl2Functor Y where
  total :=
    { obj S := gl2Functor.obj S × Y.obj S
      map f := TypeCat.ofHom fun p => ((gl2Functor.map f).hom p.1, Y.map f p.2)
      map_id _ := by ext q <;> simp only [Functor.map_id_apply] <;> rfl
      map_comp _ _ := by ext q <;> simp only [Functor.map_comp] <;> rfl }
  proj := { app S := TypeCat.ofHom fun p => p.2, naturality _ _ _ := rfl }
  act S g p := (g * p.1, p.2)
  act_one S p := Prod.ext (one_mul p.1) rfl
  act_mul S g h p := Prod.ext (mul_assoc g h p.1) rfl
  map_act f g p := Prod.ext (map_mul (gl2Functor.map f).hom g p.1) rfl
  proj_act _ _ _ := rfl
  existsUnique_act S p p' h := by
    have h' : p.2 = p'.2 := h
    refine ⟨p'.1 * p.1⁻¹, Prod.ext (inv_mul_cancel_right p'.1 p.1) h', fun g hg => ?_⟩
    have hg1 : g * p.1 = p'.1 := congrArg Prod.fst hg
    exact eq_mul_inv_of_mul_eq hg1
  locallyTrivial S y := ⟨S, 𝟙 S, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    (1, Y.map (𝟙 S) y), rfl⟩
  descent {S T} f hf y p hp hc := by
    obtain ⟨g₀, hg₀, hu⟩ := gl2_descent f hf p.1 fun T' g₁ g₂ e =>
      congrArg Prod.fst (hc T' g₁ g₂ e)
    refine ⟨(g₀, y), ⟨rfl, Prod.ext hg₀ hp.symm⟩, fun q ⟨hq, hfq⟩ => Prod.ext ?_ hq⟩
    exact hu q.1 (congrArg Prod.fst hfq)
  descent_zero S _ y := by
    have := gl2_subsingleton S
    exact ⟨(1, y), rfl, fun q hq => Prod.ext (Subsingleton.elim _ _) hq⟩
  descent_prod S₁ S₂ y p₁ p₂ h₁ h₂ := by
    obtain ⟨c, ⟨hc₁, hc₂⟩, hu⟩ := gl2_prod S₁ S₂ p₁.1 p₂.1
    refine ⟨(c, y), ⟨rfl, Prod.ext hc₁ h₁.symm, Prod.ext hc₂ h₂.symm⟩, ?_⟩
    rintro q ⟨hq, hq₁, hq₂⟩
    exact Prod.ext (hu q.1 ⟨congrArg Prod.fst hq₁, congrArg Prod.fst hq₂⟩) hq

section Groupoid

universe u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Y : CommAlgCat.{u} k ⥤ Type u}

/-- The action is free, `g • p = p ↔ g = 1`. -/
theorem act_eq_self_iff (P : PrestackTorsor G Y) (S : CommAlgCat.{u} k) (g : G.obj S)
    (p : P.total.obj S) : P.act S g p = p ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨g₀, -, hu⟩ := P.existsUnique_act S p p rfl
    exact (hu g h).trans (hu 1 (P.act_one S p)).symm
  · rintro rfl
    exact P.act_one S p

lemma proj_hom_app {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k)
    (p : P.total.obj S) : Q.proj.app S (φ.app.app S p) = P.proj.app S p :=
  congrArg (fun t : P.total ⟶ Y => t.app S p) φ.app_proj

lemma hom_app_injective {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k) :
    Function.Injective (φ.app.app S) := fun p p' h => by
  obtain ⟨g, hg, -⟩ := P.existsUnique_act S p p'
    (by rw [← proj_hom_app φ, ← proj_hom_app φ S p']; exact congrArg _ h)
  have h1 : Q.act S g (φ.app.app S p) = φ.app.app S p := by rw [← φ.app_act, hg, h]
  rw [(act_eq_self_iff Q S g _).1 h1, P.act_one] at hg
  exact hg

lemma hom_app_surjective {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k) :
    Function.Surjective (φ.app.app S) := fun q => by
  obtain ⟨T, f, hf, p, hp⟩ := P.locallyTrivial S (Q.proj.app S q)
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act T (φ.app.app T p) (Q.total.map f q)
    (by rw [proj_hom_app, hp, NatTrans.naturality_apply])
  have hφ : φ.app.app T (P.act T g p) = Q.total.map f q := by rw [φ.app_act, hg]
  have hc : ∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      P.total.map g₁ (P.act T g p) = P.total.map g₂ (P.act T g p) := fun T' g₁ g₂ e =>
    hom_app_injective φ T' (by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hφ,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, e])
  obtain ⟨p₀, ⟨hp₀, hfp₀⟩, -⟩ := P.descent f hf _ (P.act T g p) (by rw [P.proj_act, hp]) hc
  obtain ⟨q₀, -, hu⟩ := Q.descent f hf (Q.proj.app S q) (Q.total.map f q)
    (NatTrans.naturality_apply _ _ _) fun T' g₁ g₂ e => by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]
  refine ⟨p₀, (hu _ ⟨by rw [proj_hom_app, hp₀], ?_⟩).trans (hu q ⟨rfl, rfl⟩).symm⟩
  rw [← NatTrans.naturality_apply, hfp₀, hφ]

/-- Every morphism of `G`-torsors is an isomorphism (by descent). -/
theorem isIso_hom {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) : IsIso φ := by
  have hb : ∀ S, Function.Bijective (φ.app.app S) :=
    fun S => ⟨hom_app_injective φ S, hom_app_surjective φ S⟩
  let e : ∀ S, P.total.obj S ≃ Q.total.obj S := fun S => Equiv.ofBijective _ (hb S)
  have he : ∀ S q, φ.app.app S ((e S).symm q) = q := fun S q => (e S).apply_symm_apply q
  let ψ : Q ⟶ P :=
    { app := { app S := TypeCat.ofHom fun q => (e S).symm q
               naturality S T f := by
                 ext q
                 exact hom_app_injective φ T (by
                   change φ.app.app T ((e T).symm _) = φ.app.app T (P.total.map f ((e S).symm q))
                   rw [he, NatTrans.naturality_apply, he]
                   rfl) }
      app_proj := by
        ext S q
        change P.proj.app S ((e S).symm q) = Q.proj.app S q
        rw [← proj_hom_app φ, he]
      app_act S g q := hom_app_injective φ S (by
        change φ.app.app S ((e S).symm _) = φ.app.app S (P.act S g ((e S).symm q))
        rw [he, φ.app_act, he]) }
  refine ⟨ψ, PrestackTorsor.Hom.ext ?_, PrestackTorsor.Hom.ext ?_⟩
  · ext S p
    exact (e S).symm_apply_apply p
  · ext S q
    exact he S q

end Groupoid

/-- The base ring `ℚ`, as a commutative `ℚ`-algebra. -/
abbrev baseRing : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- `X = Spec ℚ`, a smooth projective variety of dimension `0`, as a prestack. -/
abbrev specQ : CommAlgCat.{0} ℚ ⥤ Type := coyoneda.obj (Opposite.op baseRing)

/-- The relative de Rham prestack `(X × Spec R)_dR/R` of `X = Spec ℚ`. -/
abbrev dR (R : CommAlgCat.{0} ℚ) : CommAlgCat.{0} ℚ ⥤ Type :=
  relativePrestack reductionFunctor specQ R

/-- The structure map `ℚ → S`. -/
def toAlg (S : CommAlgCat.{0} ℚ) : baseRing ⟶ S := CommAlgCat.ofHom (Algebra.ofId ℚ S)

/-- `Spec ℚ` is terminal: there is one map `ℚ → S`. -/
theorem baseRing_hom_ext {S : CommAlgCat.{0} ℚ} (f g : baseRing ⟶ S) : f = g :=
  CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- Points of `(Spec ℚ × Spec R)_dR/R` are determined by their `Spec R`-component. -/
theorem dR_ext {R S : CommAlgCat.{0} ℚ} {y y' : (dR R).obj S} (h : y.2 = y'.2) : y = y' :=
  Prod.ext (baseRing_hom_ext _ _) h

/-- The universal point `(ℚ → T_red, 𝟙 T)` of `(Spec ℚ × Spec T)_dR/T` over `T`. -/
def univPoint (T : CommAlgCat.{0} ℚ) : (dR T).obj T := (toAlg _, 𝟙 T)

/-- A `GL₂`-torsor over `(Spec ℚ × Spec T)_dR/T` with a point `p` over the universal
point is trivial: `(g, y) ↦ g • y*(p)`. -/
def trivialisationHom {T : CommAlgCat.{0} ℚ} (P : PrestackTorsor gl2Functor (dR T))
    (p : P.total.obj T) (hp : P.proj.app T p = univPoint T) : gl2TrivialTorsor (dR T) ⟶ P where
  app :=
    { app S := TypeCat.ofHom fun q => P.act S q.1 (P.total.map q.2.2 p)
      naturality S S' f := by
        ext q
        exact ((P.map_act f q.1 _).trans
          (congrArg _ (Functor.map_comp_apply P.total q.2.2 f p).symm)).symm }
  app_proj := by
    ext S q
    change P.proj.app S (P.act S q.1 (P.total.map q.2.2 p)) = q.2
    rw [P.proj_act, NatTrans.naturality_apply, hp]
    exact dR_ext (Category.id_comp q.2.2)
  app_act S g q := P.act_mul S g q.1 _

/-- The trivialisation as an isomorphism of torsors. -/
def trivialisation {T : CommAlgCat.{0} ℚ} (P : PrestackTorsor gl2Functor (dR T))
    (p : P.total.obj T) (hp : P.proj.app T p = univPoint T) : gl2TrivialTorsor (dR T) ≅ P :=
  @asIso _ _ _ _ (trivialisationHom P p hp) (isIso_hom _)

/-- Every `GL₂`-local system on `Spec ℚ` over `R` is trivial after a faithfully flat `R → T`. -/
theorem exists_trivialising (R : CommAlgCat.{0} ℚ) (L : DeRhamLocalSystem gl2Functor specQ R) :
    ∃ (T : CommAlgCat.{0} ℚ) (f : R ⟶ T), (f.hom : R →+* T).FaithfullyFlat ∧
      Nonempty ((DeRhamLocalSystem.baseChange f).obj L ≅ gl2TrivialTorsor (dR T)) := by
  obtain ⟨T, f, hf, p, hp⟩ := L.locallyTrivial R (univPoint R)
  refine ⟨T, f, hf, ⟨(trivialisation ((DeRhamLocalSystem.baseChange f).obj L)
    ⟨(univPoint T, p), ?_⟩ rfl).symm⟩⟩
  rw [hp]
  exact dR_ext ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The base change of the trivial local system is trivial. -/
theorem nonempty_iso_baseChange_trivial (T : CommAlgCat.{0} ℚ) :
    Nonempty ((DeRhamLocalSystem.baseChange (toAlg T)).obj (gl2TrivialTorsor (dR baseRing)) ≅
      gl2TrivialTorsor (dR T)) :=
  ⟨(trivialisation ((DeRhamLocalSystem.baseChange (toAlg T)).obj (gl2TrivialTorsor (dR baseRing)))
    ⟨(univPoint T, (1, (relativePrestackMap _ _ (toAlg T)).app T (univPoint T))), rfl⟩ rfl).symm⟩

/-- `Spec ℚ → Spec ℚ` induced by the identity is the identity. -/
theorem spec_algebraMap_self : Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = 𝟙 _ := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- Every classifying map of `GL₂`-local systems on `Spec ℚ` is constant: the point of a family
over `R` is `Spec R → Spec ℚ` followed by the point of the trivial local system. -/
theorem classifier_map_eq {Y : Scheme.{0}} {s : Y ⟶ Spec (.of ℚ)}
    (c : DeRhamLocalSystem.Classifier gl2Functor specQ Y s) (R : CommAlgCat.{0} ℚ)
    (L : DeRhamLocalSystem gl2Functor specQ R) :
    c.map R L = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) ≫
      c.map baseRing (gl2TrivialTorsor (dR baseRing)) := by
  obtain ⟨T, f, hf, ⟨e⟩⟩ := exists_trivialising R L
  obtain ⟨e'⟩ := nonempty_iso_baseChange_trivial T
  have hepi : Epi (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) := by
    obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.toRingHom)).2 hf
    exact Flat.epi_of_flat_of_surjective _
  refine hepi.left_cancellation _ _ ?_
  rw [← c.map_baseChange f L, c.map_eq_of_iso T _ _ ⟨e ≪≫ e'.symm⟩, c.map_baseChange,
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact (f.hom.commutes x).symm

/-- The coarse classifying map of `GL₂`-local systems on `Spec ℚ`: every family over `R` goes to
the structure map `Spec R → Spec ℚ`.
Catalogue: rt-def-de-rham-moduli-space. -/
def pointClassifier :
    DeRhamLocalSystem.Classifier gl2Functor specQ (Spec (.of ℚ)) (𝟙 _) where
  map R _ := Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
  map_comp _ _ := Category.comp_id _
  map_eq_of_iso _ _ _ _ := rfl
  map_baseChange v _ := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (v.hom.commutes x).symm

/-- Simpson's de Rham moduli space `M_DR(X, 2)` of `X = Spec ℚ` (a smooth projective variety of
dimension `0`), `G = GL₂`: it is `Spec ℚ`, every rank-`2` flat bundle being fpqc-locally trivial.
Catalogue: rt-def-de-rham-moduli-space. -/
def deRhamModuliSpecQGL2 : DeRhamModuliSpace gl2Functor specQ where
  space := Spec (.of ℚ)
  toBase := 𝟙 _
  classifier := pointClassifier
  universal Y s c := by
    refine ⟨c.map baseRing (gl2TrivialTorsor (dR baseRing)), ⟨?_, fun R L => ?_⟩, ?_⟩
    · exact (c.map_comp _ _).trans spec_algebraMap_self
    · exact (classifier_map_eq c R L).symm
    · rintro f' ⟨-, hf'⟩
      have h := hf' baseRing (gl2TrivialTorsor (dR baseRing))
      change Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) ≫ f' = _ at h
      rwa [spec_algebraMap_self, Category.id_comp] at h

section Exponential

/-- The affine line `𝔸¹_ℚ`, `R ↦ R`. -/
abbrev lineQ : CommAlgCat.{0} ℚ ⥤ Type := forget (CommAlgCat.{0} ℚ)

/-- The total space of the trivial line bundle on `𝔸¹_ℚ`, `R ↦ R × R`. -/
def trivialLineBundle : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := R × R
  map f := TypeCat.ofHom (Prod.map f.hom f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bundle projection `(x, v) ↦ x`. -/
def trivialLineBundleProj : trivialLineBundle ⟶ lineQ where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- Infinitely close points of `𝔸¹` differ by a nilpotent. -/
theorem isNilpotent_sub_of_infinitelyClose {R : CommAlgCat.{0} ℚ} {α β : R}
    (h : InfinitelyClose lineQ α β) : IsNilpotent (β - α) := by
  change Ideal.Quotient.mkₐ ℚ (nilradical R) α = Ideal.Quotient.mkₐ ℚ (nilradical R) β at h
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h
  rw [← mem_nilradical, ← neg_sub]
  exact (nilradical R).neg_mem h

/-- `exp(γ - β) exp(β - α) = exp(γ - α)` for nilpotent differences. -/
theorem exp_sub_mul_exp_sub {R : CommAlgCat.{0} ℚ} {α β γ : R} (h₁ : IsNilpotent (γ - β))
    (h₂ : IsNilpotent (β - α)) :
    IsNilpotent.exp (γ - β) * IsNilpotent.exp (β - α) = IsNilpotent.exp (γ - α) := by
  rw [← IsNilpotent.exp_add_of_commute (Commute.all _ _) h₁ h₂, sub_add_sub_cancel]

/-- The exponential D-module `𝒪·eˣ` on `𝔸¹_ℚ` (the connection `∇ = d - dx` on `𝒪`, whose
horizontal section is `eˣ`) as Grothendieck's stratification on the trivial line bundle
`𝔸¹ × 𝔸¹ → 𝔸¹`: over infinitely close `α, β ∈ R`, `φ_αβ(α, v) = (β, exp(β - α) v)`.
Catalogue: rt-def-stratification-4. -/
def expStratification : Stratification trivialLineBundleProj where
  equiv α β h :=
    { toFun := fun z => ⟨(β, IsNilpotent.exp (β - α) * z.1.2), rfl⟩
      invFun := fun z => ⟨(α, IsNilpotent.exp (α - β) * z.1.2), rfl⟩
      left_inv := fun z => by
        have hn := isNilpotent_sub_of_infinitelyClose h
        refine Subtype.ext (Prod.ext z.2.symm ?_)
        change IsNilpotent.exp (α - β) * (IsNilpotent.exp (β - α) * z.1.2) = z.1.2
        rw [← mul_assoc, exp_sub_mul_exp_sub (by rw [← neg_sub]; exact hn.neg) hn, sub_self,
          IsNilpotent.exp_zero, one_mul]
      right_inv := fun z => by
        have hn := isNilpotent_sub_of_infinitelyClose h
        refine Subtype.ext (Prod.ext z.2.symm ?_)
        change IsNilpotent.exp (β - α) * (IsNilpotent.exp (α - β) * z.1.2) = z.1.2
        rw [← mul_assoc, exp_sub_mul_exp_sub hn (by rw [← neg_sub]; exact hn.neg), sub_self,
          IsNilpotent.exp_zero, one_mul] }
  natural f α β h h' z := by
    refine Prod.ext rfl ?_
    change IsNilpotent.exp (f.hom β - f.hom α) * f.hom z.1.2 =
      f.hom (IsNilpotent.exp (β - α) * z.1.2)
    rw [map_mul, IsNilpotent.map_exp (isNilpotent_sub_of_infinitelyClose h), map_sub]
  cocycle α β γ hαβ hβγ hαγ z := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change IsNilpotent.exp (γ - β) * (IsNilpotent.exp (β - α) * z.1.2) =
      IsNilpotent.exp (γ - α) * z.1.2
    rw [← mul_assoc, exp_sub_mul_exp_sub (isNilpotent_sub_of_infinitelyClose hβγ)
      (isNilpotent_sub_of_infinitelyClose hαβ)]

/-- The stratification is not the trivial one: over `ℚ[ε]`, transport from `0` to `ε` sends the
vector `1` to `exp ε = 1 + ε` (the horizontal section `eˣ`). -/
theorem expStratification_zero_eps (h : InfinitelyClose lineQ (R := CommAlgCat.of ℚ (DualNumber ℚ))
      (0 : DualNumber ℚ) DualNumber.eps) :
    (expStratification.equiv _ _ h ⟨((0 : DualNumber ℚ), (1 : DualNumber ℚ)), rfl⟩).1.2 =
      1 + DualNumber.eps := by
  change IsNilpotent.exp ((DualNumber.eps : DualNumber ℚ) - 0) * 1 = 1 + DualNumber.eps
  have h2 : ((DualNumber.eps : DualNumber ℚ) - 0) ^ 2 = 0 := by
    rw [sub_zero, pow_two, DualNumber.eps_mul_eps]
  rw [mul_one, IsNilpotent.exp_eq_sum h2]
  simp [Finset.sum_range_succ]

end Exponential

end RT.Witnesses.AlgebraicGeometry.DModule.IntegrableConnection
