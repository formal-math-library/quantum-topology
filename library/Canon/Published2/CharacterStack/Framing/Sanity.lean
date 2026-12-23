/-
Tests for the framings of local systems.
-/
import Canon.CharacterStack.Basic.Sanity
import Canon.Published2.CharacterStack.Framing

/-!
# Tests for framings

* a framing with monodromy `ρ` is the same as a morphism to the point of the character stack that
  `ρ` defines on trivial torsors: the framings are the points of the fibre of the map from the
  homomorphisms to the character stack;
* every homomorphism is the monodromy of a local system with a framing;
* two framings over the same map differ by a unique family of points of the group, which conjugates
  one monodromy into the other; for the trivial group there is at most one;
* every local system on a path-connected space has a framing over a faithfully flat extension;
* for the group `μ₂` over the real numbers there is a local system on every nonempty space that has
  no framing over `ℝ` and has one over `ℂ`.
-/

namespace Published2.CharacterStackFramingTests

open AffineGroup CategoryTheory Published2.CharacterStack
open _root_.CharacterStack (HomQuotientPoint ofRep complexObj)

open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [TopologicalSpace X]

section Trivial

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {Γ : Type w} [Group Γ]

/-- The trivialisation of a torsor over `S` that a point defines, on functions. -/
private noncomputable def trivialisation (P : Torsor k H R) (p : P.carrier →ₐ[k] S) :
    P.carrier →ₐ[k] S ⊗[k] H :=
  (Algebra.TensorProduct.map p (AlgHom.id k H)).comp P.coact

private theorem isHom_map (p : R →ₐ[k] S) :
    Torsor.IsHom p (Torsor.trivial k H R) (Torsor.trivial k H S)
      (Algebra.TensorProduct.map p (AlgHom.id k H)) := by
  refine ⟨fun r => ?_, fun b => ?_⟩
  · change Algebra.TensorProduct.map p (AlgHom.id k H) (r ⊗ₜ[k] (1 : H)) = p r ⊗ₜ[k] (1 : H)
    simp
  · change Torsor.trivialCoact k H S (Algebra.TensorProduct.map p (AlgHom.id k H) b) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map p (AlgHom.id k H)) (AlgHom.id k H)
        (Torsor.trivialCoact k H R b)
    have h2 : ∀ (r : R) (t : H ⊗[k] H), (TensorProduct.assoc k S H H).symm (p r ⊗ₜ[k] t) =
        Algebra.TensorProduct.map (Algebra.TensorProduct.map p (AlgHom.id k H)) (AlgHom.id k H)
          ((TensorProduct.assoc k R H H).symm (r ⊗ₜ[k] t)) := by
      intro r t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul r h =>
      rw [Algebra.TensorProduct.map_tmul, Torsor.trivialCoact_tmul, Torsor.trivialCoact_tmul, h2]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem isHom_trivialisation (P : Torsor k H R) (p : P.carrier →ₐ[k] S) (f : R →ₐ[k] S)
    (h : p.comp P.str = f) : Torsor.IsHom f P (Torsor.trivial k H S) (trivialisation P p) := by
  subst h
  exact (Torsor.isHom_coact P).comp (isHom_map p)

private theorem unitSection_trivialisation (P : Torsor k H R) (p : P.carrier →ₐ[k] S) :
    (Torsor.unitSection (k := k) (H := H) (R := S)).comp (trivialisation P p) = p := by
  refine AlgHom.ext fun b => ?_
  have h1 : ∀ x : P.carrier ⊗[k] H, Torsor.unitSection (k := k) (H := H) (R := S)
      (Algebra.TensorProduct.map p (AlgHom.id k H) x) =
        p (TensorProduct.rid k P.carrier ((Coalgebra.counit (R := k) (A := H)).lTensor P.carrier x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c h => simp [Torsor.unitSection, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  change Torsor.unitSection (k := k) (H := H) (R := S)
      (Algebra.TensorProduct.map p (AlgHom.id k H) (P.coact b)) = p b
  rw [h1, P.counit]
  simp

private theorem trivialisation_unitSection (P : Torsor k H R) (f : R →ₐ[k] S)
    (φ : P.carrier →ₐ[k] S ⊗[k] H) (h : Torsor.IsHom f P (Torsor.trivial k H S) φ) :
    trivialisation P (Torsor.unitSection.comp φ) = φ := by
  have h1 : ∀ x : P.carrier ⊗[k] H,
      Algebra.TensorProduct.map (Torsor.unitSection.comp φ) (AlgHom.id k H) x =
        Algebra.TensorProduct.map Torsor.unitSection (AlgHom.id k H)
          (Algebra.TensorProduct.map φ (AlgHom.id k H) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c h => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  refine AlgHom.ext fun b => (h1 (P.coact b)).trans ?_
  have h2 : Algebra.TensorProduct.map φ (AlgHom.id k H) (P.coact b) = Torsor.trivialCoact k H S (φ b) :=
    (h.2 b).symm
  rw [h2]
  exact AlgHom.congr_fun Torsor.unitSection_tensor_comp_trivialCoact (φ b)

private theorem map_trivialisation (x : HomQuotientPoint k H Γ R) (p : x.torsor.carrier →ₐ[k] S)
    (γ : Γ) : Points.map (trivialisation x.torsor p) (x.rep γ) =
      HomQuotientPoint.trivialRep ((Points.map p).comp x.rep) γ := by
  have h1 : trivialisation x.torsor p = Torsor.act x.torsor ((Torsor.trivialStr k H S).comp p)
      (Torsor.universalPoint k H S) := by
    refine AlgHom.ext fun b => ?_
    change Algebra.TensorProduct.map p (AlgHom.id k H) (x.torsor.coact b) =
      Algebra.TensorProduct.lift ((Torsor.trivialStr k H S).comp p)
        (Torsor.universalPoint k H S).hom (fun _ _ => Commute.all _ _) (x.torsor.coact b)
    congr 1
    refine Algebra.TensorProduct.ext' fun a h => ?_
    simp [Torsor.universalPoint, Torsor.trivialStr_apply]
  rw [h1, HomQuotientPoint.map_act_rep, HomQuotientPoint.trivialRep_apply, MonoidHom.comp_apply,
    Points.map_comp]

end Trivial

/-- The framings are the points of the fibre, over the local system `x`, of the map from the
homomorphisms to the character stack: a framing with monodromy `ρ` is the same as a morphism from
`x` to the point that `ρ` defines on trivial torsors, and it is the preimage of the unit section. -/
theorem framing_equiv_hom (x : (CharacterStack k H X).obj) {S : CommAlgCat.{u} k}
    (f : (CharacterStack k H X).p.obj x ⟶ S)
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* Points k H S) :
    ∃ e : {F : Framing x f // F.monodromy = ρ} ≃
        {φ : x ⟶ ofRep S ρ // (CharacterStack k H X).p.map φ = f},
      ∀ F c, (Torsor.unitSection (k := k) (H := H) (R := S)).comp ((e F).1.1.2 c) = F.1.point c := by
  refine ⟨⟨fun F => ⟨⟨(f, fun c => trivialisation (x.2 c).torsor (F.1.point c)), fun c =>
      ⟨isHom_trivialisation _ _ _ (F.1.comp_str c), fun γ => ?_⟩⟩, rfl⟩,
    fun φ => ⟨⟨fun c => Torsor.unitSection.comp (φ.1.1.2 c), fun c => ?_⟩, ?_⟩,
    fun F => ?_, fun φ => ?_⟩, fun F c => unitSection_trivialisation _ _⟩
  · have h := congrFun F.2 c
    refine (map_trivialisation (x.2 c) (F.1.point c) γ).trans ?_
    change HomQuotientPoint.trivialRep (F.1.monodromy c) γ = HomQuotientPoint.trivialRep (ρ c) γ
    rw [h]
  · obtain ⟨φ, rfl⟩ := φ
    refine AlgHom.ext fun r => ?_
    have h1 := (φ.2 c).1.1 r
    have h2 := AlgHom.congr_fun (Torsor.unitSection_comp_trivialStr (k := k) (H := H) (R := S))
      (φ.1.1.hom r)
    exact (congrArg (Torsor.unitSection (k := k) (H := H) (R := S)) h1).trans h2
  · funext c
    refine MonoidHom.ext fun γ => ?_
    have h1 := (φ.1.2 c).2 γ
    refine ((Points.map_comp _ _ _).trans (congrArg (Points.map Torsor.unitSection) h1)).trans ?_
    change Points.map Torsor.unitSection (HomQuotientPoint.trivialRep (ρ c) γ) = ρ c γ
    rw [HomQuotientPoint.trivialRep_apply, map_mul, map_mul, map_inv,
      Torsor.map_unitSection_universalPoint, ← Points.map_comp,
      Torsor.unitSection_comp_trivialStr, Points.map_id, inv_one, one_mul, mul_one]
  · exact Subtype.ext (Framing.ext (funext fun c => unitSection_trivialisation _ _))
  · obtain ⟨φ, rfl⟩ := φ
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun c => ?_)))
    exact trivialisation_unitSection _ _ _ (φ.2 c).1

/-- Every family of homomorphisms to the points of the group is the monodromy of a local system with
a framing. -/
theorem exists_framing_monodromy_eq {k H X : Type} [Field k] [CommRing H] [HopfAlgebra k H]
    [TopologicalSpace X] (S : CommAlgCat.{0} k)
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* Points k H S) :
    ∃ (x : (CharacterStack k H X).obj) (f : (CharacterStack k H X).p.obj x ⟶ S) (F : Framing x f),
      IsIso f ∧ F.monodromy = ρ := by
  obtain ⟨e, -⟩ := framing_equiv_hom (ofRep S ρ) (𝟙 S) ρ
  exact ⟨ofRep S ρ, 𝟙 S, (e.symm ⟨𝟙 _, rfl⟩).1, inferInstanceAs (IsIso (𝟙 S)),
    (e.symm ⟨𝟙 _, rfl⟩).2⟩

section Change

variable {x : (CharacterStack k H X).obj} {S : CommAlgCat.{u} k}
  {f : (CharacterStack k H X).p.obj x ⟶ S}

/-- Two framings over the same map differ by a unique family of points of the group. -/
theorem existsUnique_act_eq (F F' : Framing x f) : ∃! g : ZerothHomotopy X → Points k H S,
    ∀ c, Torsor.act (x.2 c).torsor (F.point c) (g c) = F'.point c := by
  have h : ∀ c, ∃! g : Points k H S, Torsor.act (x.2 c).torsor (F.point c) g = F'.point c :=
    fun c => Torsor.existsUnique_act_eq _ _ _ fun r =>
      AlgHom.congr_fun ((F.comp_str c).trans (F'.comp_str c).symm) r
  choose g hg hg' using h
  exact ⟨g, hg, fun g' h' => funext fun c => hg' c _ (h' c)⟩

/-- A change of the framing conjugates the monodromy. -/
theorem monodromy_of_act_eq (F F' : Framing x f) (g : ZerothHomotopy X → Points k H S)
    (h : ∀ c, Torsor.act (x.2 c).torsor (F.point c) (g c) = F'.point c) (c : ZerothHomotopy X)
    (γ : FundamentalGroup X c.out) :
    F'.monodromy c γ = (g c)⁻¹ * F.monodromy c γ * g c := by
  change Points.map (F'.point c) ((x.2 c).rep γ) = (g c)⁻¹ * Points.map (F.point c) _ * g c
  rw [← h c]
  exact HomQuotientPoint.map_act_rep _ _ _ _

end Change

/-- The homomorphisms cover the character stack of a path-connected space: every local system has a
framing over a faithfully flat extension. -/
theorem exists_faithfullyFlat_framing [PathConnectedSpace X] (x : (CharacterStack k H X).obj) :
    ∃ (S : CommAlgCat.{u} k) (f : (CharacterStack k H X).p.obj x ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ Nonempty (Framing x f) := by
  let c₀ : ZerothHomotopy X := ZerothHomotopy.mk (Classical.arbitrary X)
  refine ⟨CommAlgCat.of k (x.2 c₀).torsor.carrier, CommAlgCat.ofHom (x.2 c₀).torsor.str,
    (x.2 c₀).torsor.faithfullyFlat, ?_⟩
  have h : ∀ c, ∃ p : (x.2 c).torsor.carrier →ₐ[k] (x.2 c₀).torsor.carrier,
      p.comp (x.2 c).torsor.str = (x.2 c₀).torsor.str := fun c => by
    obtain rfl := Subsingleton.elim c₀ c
    exact ⟨AlgHom.id k _, rfl⟩
  choose p hp using h
  exact ⟨⟨p, hp⟩⟩

/-- A local system for the trivial group has at most one framing over each map. -/
theorem subsingleton_framing (x : (CharacterStack ℝ ℝ X).obj) {S : CommAlgCat ℝ}
    (f : (CharacterStack ℝ ℝ X).p.obj x ⟶ S) : Subsingleton (Framing x f) := by
  refine ⟨fun F F' => Framing.ext ?_⟩
  obtain ⟨g, hg, -⟩ := existsUnique_act_eq F F'
  obtain ⟨g', hg', -⟩ := existsUnique_act_eq F F
  have h : g = g' := by
    funext c
    refine Points.ext fun r => ?_
    have h1 := (g c).hom.commutes r
    have h2 := (g' c).hom.commutes r
    exact h1.trans h2.symm
  subst h
  exact funext fun c => (hg' c).symm.trans (hg c)

/-- The local system for `μ₂` whose fibres are the complex numbers has no framing over `ℝ`. -/
theorem isEmpty_framing_complexObj [Nonempty X] :
    IsEmpty (Framing (complexObj X) (𝟙 (CommAlgCat.of ℝ ℝ))) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun F => Torsor.isEmpty_algHom_complexTorsor.false (F.point (ZerothHomotopy.mk x))⟩

/-- It has a framing over `ℂ`. -/
theorem nonempty_framing_complexObj :
    Nonempty (Framing (complexObj X) (CommAlgCat.ofHom (Algebra.ofId ℝ ℂ))) :=
  ⟨⟨fun _ => AlgHom.id ℝ ℂ, fun _ => rfl⟩⟩

end Published2.CharacterStackFramingTests
