# ZEROZONE Research Institute · 제로존 연구소 (Yun Jong Seok)

## Public research / 공개 연구 자료

- [aiXiv 난제 성과판 · Problem & research achievements](aixiv/README.md) — 공개 난제 원문, 실제 논문, 입증 범위, 버전 및 등재 상태를 함께 기록합니다.
- [논문 제출 오답노트 체크리스트 · Submission quality gates](aixiv/quality-checklist.md) — 모든 신규 원고의 원전·증명·재현성·공개 검수 기준.

- [연구 홈 · Research home](https://soulrise00.github.io/-RH/) — 두 연구의 소개와 한영 논문·그림 해설.
- [07 · 소수합의 상쇄 / Cancellation in sparse prime sums](docs/research-07/07-paper) · [그림 해설 / Visual guides](docs/research-07/07-visual-guides)
- [소수에서 공간으로 / From Primes to Space](docs/physics) — 접힌 격자에 관한 수학 모형 / A mathematical model of folded lattice graphs.

아래는 기존 Lean 검증 프로젝트의 기술 안내입니다. / Below are the technical notes for the existing Lean projects.

이 저장소는 Yun Jong Seok의 리만 가설 연구에 딸린 Lean 4 형식 증명을 공개하고
GitHub Actions로 자동 검사하기 위한 저장소입니다.

AI 도구나 다른 사람이 검사 결과를 읽고 다시 검사하는 방법은 [AGENTS.md](AGENTS.md)에 정리했습니다.

[![Lean check](https://github.com/soulrise00/-RH/actions/workflows/lean.yml/badge.svg)](https://github.com/soulrise00/-RH/actions/workflows/lean.yml)

## 구성

| 경로 | 내용 |
|---|---|
| `rhlean/` | 산술적 경로(명제 (G) ⇒ 리만 가설)를 형식화한 Lean 프로젝트 (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1) |
| `grh-lean/` | 공개 저장소 [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (커밋 `72fead10`)의 사본. 수정하지 않았음 |
| `scripts/` | 검사 스크립트 |
| `.github/workflows/lean.yml` | 자동 검사 워크플로 |

## 자동 검사가 하는 일

저장소에 push하면 두 작업 가운데 파일이 바뀐 쪽만 돌아갑니다(첫 push, 워크플로 파일 변경, Actions 탭의 수동 실행에서는 둘 다). README 같은 문서만 바뀐 push에서는 검사를 다시 하지 않습니다.

1. **rhlean**: `rhlean/`의 모든 `Q*.lean` 파일을 하나씩 Lean으로 검사합니다. 다음 중 하나라도 있으면 실패합니다.
   - 컴파일 오류
   - `sorry`(증명이 비어 있는 선언)
   - `#print axioms` 결과에 표준 공리 세 개(`propext`, `Classical.choice`, `Quot.sound`) 밖의 공리가 나타남
   - 파일 안에서 `axiom`을 직접 선언함
   - `#print axioms` 줄이 하나도 없는 파일이 있음(모든 파일이 자기 정리의 공리 목록을 출력해야 함)

   핵심 정리의 공리 점검 결과가 작업 요약에 표시됩니다.
   - `Glog_implies_RH`, `G_implies_RH`: 아래 명제 (G)에서 Mathlib의 `RiemannHypothesis`를 이끌어 냄
   - `landau_mellin`: Landau 보조정리의 Mellin 형태
2. **grh-compact**: `grh-lean/grh-compact`를 빌드하고, 다섯 주정리(`riemannHypothesis` 등)가 표준 공리 세 개에만 의존하는지 확인합니다.
   - 이 빌드는 몇 시간이 걸립니다. GitHub 작업 시간 제한(6시간)에 걸리면 중간 결과가 캐시에 남으므로, 워크플로를 다시 실행하면 이어서 빌드합니다.

모든 로그는 각 실행의 Artifacts에 90일간 보관됩니다.

## 검사가 보증하는 것과 보증하지 않는 것

- Lean이 검사하는 것은 Lean 파일입니다. PDF 논문의 문장을 직접 검사하지는 않습니다.
  - 논문은 그 논문의 정리를 옮긴 Lean 파일이 증명하는 범위까지만 기계 검증된 것입니다.
  - Lean 진술이 논문의 진술을 정확히 옮겼는지는 사람이 대조해야 합니다.
- **`rhlean`**: Lean으로 증명된 것은 다음 함의입니다.
  > (G) 어떤 상수 C, X₀, a에 대해 X ≥ X₀에서 B(X) ≤ C√X (log 2X)^a 이면 리만 가설이 성립한다.

  여기서 B(X)는 `Q41dG5_GlogRH.lean`의 `Bfun`입니다. **명제 (G) 자체는 아직 증명되지 않았습니다.** 따라서 이 프로젝트는 리만 가설을 증명하지 않습니다.
- **`grh-lean`**: 이 빌드가 인증하는 것은 grh-lean compact 판의 Lean 증명입니다.
  - 이 증명은 Levent Alpöge의 증명을 바탕으로 한 공개 Lean 증명입니다(자세한 출처는 `grh-lean/README.md`와 각 판의 `NOTICE`, `ATTRIBUTION.md`).
- Lean 검사는 Lean 커널과 Mathlib을 신뢰한다는 전제 위에 있습니다.

## 직접 검사하기

```bash
# rhlean
cd rhlean
lake exe cache get
lake env lean Q41dG5_GlogRH.lean   # 마지막 줄에 Glog_implies_RH의 공리 목록이 출력됨
cd .. && bash scripts/check_rhlean.sh # 전체 파일 검사

# grh-lean compact 판
cd grh-lean/grh-compact
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

## 라이선스

- `grh-lean/`은 Apache License 2.0을 따르며, 원본의 `LICENSE`, `NOTICE`, `ATTRIBUTION.md`를 그대로 두었습니다.
- 그 밖의 파일(`rhlean/` 등)의 저작권은 Yun Jong Seok에게 있습니다.

---

## English summary

This repository holds Lean 4 files for Yun Jong Seok's research on the Riemann Hypothesis. See the public research links above for the bilingual papers and visual guides. The Lean files are checked automatically by GitHub Actions; a push reruns only the job whose files changed.

- `rhlean/` formalizes the implication **(G) ⇒ RH** (`Glog_implies_RH`). Here (G) is a bound B(X) ≤ C√X (log 2X)^a. **(G) itself is not proved, so this project does not prove RH.** CI fails on any compile error, any `sorry`, any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, any `axiom` declaration, or a file with no `#print axioms` line.
- `grh-lean/` is an unmodified copy of the public grh-lean project (commit `72fead10`, Apache-2.0), a Lean proof based on Levent Alpöge's. CI builds the compact edition and checks the axioms of its five main theorems. A build can take several hours; if it hits GitHub's 6-hour limit, rerun the workflow and it resumes from cache.
- Lean checks Lean files, not PDFs. A paper is machine-checked only as far as its own Lean files prove its theorems.
