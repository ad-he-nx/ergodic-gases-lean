module

public import Gases.Tables

@[expose] public section
/-! The exact subdivisions from the uploaded certificate. Terms are integer
polynomials, reduced directly by the Lean kernel. -/
namespace Gases.Certificate

def neg : Edge := ⟨-1,0,1⟩
def lo : Edge := ⟨-2,-1,2⟩
def hi : Edge := ⟨-1,0,2⟩
def up : Edge := ⟨0,1,2⟩
def top : Edge := ⟨1,2,2⟩
def pL : Edge := ⟨-384,-57,640⟩
def pR : Edge := ⟨-57,270,640⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem checkP : Pcert.verify (unit,unit,par) = true := by decide +kernel
theorem checkB : Bcert.verify (signed,signed,par) = true := by decide +kernel
theorem checkK₁ : Kcert.verify (neg,neg,par) = true := by decide +kernel
theorem checkK₂ : Kcert.verify (lo,unit,pL) = true := by decide +kernel
theorem checkK₃ : Kcert.verify (hi,unit,pL) = true := by decide +kernel
theorem checkK₄ : Kcert.verify (neg,unit,pR) = true := by decide +kernel
theorem checkK₅ : Kcert.verify (up,neg,pL) = true := by decide +kernel
theorem checkK₆ : Kcert.verify (top,neg,pL) = true := by decide +kernel
theorem checkK₇ : Kcert.verify (unit,neg,pR) = true := by decide +kernel
theorem checkK₈ : Kcert.verify (unit,unit,par) = true := by decide +kernel

end Gases.Certificate
