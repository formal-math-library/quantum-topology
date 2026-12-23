import Canon.RepresentationTheory.GeometricLanglands.Relative.TraceFunction
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Free


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.TraceFunction

universe u v

def scalarRep {Λ : Type u} [Field Λ] (V : Type u) [AddCommGroup V] [Module Λ V] (a : Λˣ) :
    Rep.{u} Λ (Multiplicative ℤ) :=
  Rep.of ((Units.coeHom (Module.End Λ V)).comp
    (zpowersHom (Module.End Λ V)ˣ (Units.map (Algebra.lsmul Λ Λ V).toRingHom.toMonoidHom a)))

theorem scalarRep_ρ_one {Λ : Type u} [Field Λ] (V : Type u) [AddCommGroup V] [Module Λ V]
    (a : Λˣ) (v : (scalarRep V a).V) :
    (scalarRep V a).ρ (Multiplicative.ofAdd 1) v = (a : Λ) • v := by
  simp [scalarRep, Rep.of_ρ]
  rfl

theorem scalarRep_ρ_eq {Λ : Type u} [Field Λ] (V : Type u) [AddCommGroup V] [Module Λ V]
    (a : Λˣ) :
    (scalarRep V a).ρ (Multiplicative.ofAdd 1) = (a : Λ) • (1 : Module.End Λ (scalarRep V a).V) :=
  LinearMap.ext fun v => by rw [scalarRep_ρ_one]; rfl

theorem weilTrace_scalarRep {Λ : Type u} [Field Λ] (V : Type u) [AddCommGroup V] [Module Λ V]
    [Module.Finite Λ V] (a : Λˣ) :
    (scalarRep V a).weilTrace = (a : Λ) * Module.finrank Λ V := by
  have : Module.Finite Λ (scalarRep V a).V := inferInstanceAs (Module.Finite Λ V)
  rw [Rep.weilTrace, scalarRep_ρ_eq, map_smul, LinearMap.trace_one, smul_eq_mul]
  rfl

def affineLineF2 : Scheme.Spec.obj (Opposite.op (CommRingCat.of (Polynomial (ZMod 2)))) ⟶
    Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))


end RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.TraceFunction
