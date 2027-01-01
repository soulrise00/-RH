# AI 도구를 위한 안내 (ChatGPT 등) / Guide for AI tools

이 파일은 ChatGPT를 비롯한 AI 도구나 사람이 이 저장소를 읽고 Lean 검사를 다시 돌릴 때 따라야 할 절차를 적은 것입니다.
This file tells AI tools (including ChatGPT) and human readers how to read this repository and rerun its Lean checks.

저장소 / Repository: https://github.com/soulrise00/-RH
소유자·저자 / Owner and author: Yun Jong Seok

## 1. 무엇이 들어 있는가 / Contents

| 경로 | 내용 |
|---|---|
| `rhlean/` | 명제 (G) ⇒ 리만 가설을 형식화한 Lean 4 프로젝트 (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1) |
| `grh-lean/` | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) 커밋 `72fead10`의 수정하지 않은 사본 (Apache-2.0) |
| `scripts/check_rhlean.sh` | `rhlean/`의 모든 파일을 검사하고 오류, `sorry`, 표준 밖 공리를 찾음 |
| `scripts/check_grh_axioms.sh` | grh-compact 판의 주정리 다섯 개의 공리를 확인 |
| `.github/workflows/lean.yml` | push하면 파일이 바뀐 쪽의 검사를 GitHub Actions에서 자동 실행 |

논문 파일(PDF, LaTeX)은 들어 있지 않습니다. / No paper files (PDF, LaTeX) are included.

## 2. 검사 결과 읽는 곳 / Where to read the check results

- Actions 탭: https://github.com/soulrise00/-RH/actions
- 각 실행의 요약(Summary)에 파일 수, 오류 수, `sorry` 수, 표준 밖 공리 수, 주정리의 공리 목록이 표시됩니다.
- 전체 로그는 각 실행의 Artifacts(`rhlean-logs`, `grh-compact-logs`)에 90일간 보관됩니다.
- 공개 저장소이므로 로그인 없이 누구나, 어떤 AI 도구든 결과를 읽을 수 있습니다.

## 3. 직접 다시 검사하기 / Rerun the checks

Lean이 설치되어 있지 않으면 먼저 [elan](https://github.com/leanprover/elan)을 설치합니다. 각 프로젝트의 `lean-toolchain`에 맞는 버전이 자동으로 설치됩니다.

```bash
git clone https://github.com/soulrise00/-RH.git
cd -RH

# rhlean: 명제 (G) ⇒ RH
cd rhlean
lake exe cache get
lake env lean Q41dG5_GlogRH.lean
cd .. && bash scripts/check_rhlean.sh

# grh-lean compact 판 (몇 시간이 걸리고 메모리를 많이 씀)
cd grh-lean/grh-compact
lake exe cache get
lake build
cd ../.. && bash scripts/check_grh_axioms.sh
```

GitHub Actions에서 다시 실행하려면 Actions 탭에서 "Lean check" 워크플로의 "Run workflow"를 누릅니다. 저장소에 쓰기 권한이 있어야 합니다.

## 4. 통과로 판단하는 기준 / What counts as passing

- `rhlean`: 모든 파일의 종료 코드가 0이고, `declaration uses 'sorry'`가 없으며, 어떤 파일도 `axiom`을 선언하지 않고, 모든 파일에 `#print axioms` 줄이 있으며, 모든 `#print axioms` 줄이 `propext`, `Classical.choice`, `Quot.sound`만 나열하고, `'Glog_implies_RH' depends on axioms: [propext, Classical.choice, Quot.sound]` 줄이 있어야 합니다.
- `grh-compact`: 빌드가 성공하고, 주정리 다섯 개가 모두 위 표준 공리 세 개에만 의존해야 합니다.

## 5. 결과를 보고할 때 지킬 것 / Rules for reporting results

1. Lean이 검사하는 것은 Lean 파일뿐입니다. PDF 논문은 검사 대상이 아니며, 이 저장소에는 논문이 없습니다.
2. `rhlean`이 증명하는 것은 "명제 (G)이면 리만 가설"이라는 함의입니다. **명제 (G) 자체는 증명되지 않았으므로, 이 프로젝트는 리만 가설을 증명하지 않습니다.**
3. `grh-lean`의 빌드는 grh-lean compact 판의 Lean 증명을 인증합니다. 이 증명은 Levent Alpöge의 증명을 바탕으로 한 공개 Lean 증명입니다.
4. Lean 진술이 어떤 논문의 진술을 정확히 옮겼는지는 Lean이 판단하지 않습니다. 사람이 대조해야 합니다.
5. 실행하지 않은 검사를 통과했다고 쓰지 마십시오. 결과는 Actions 기록이나 직접 실행한 로그로 확인한 것만 적으십시오.

## 6. aiXiv 논문 작성·투고 품질 기준 / Manuscript submission gates

- [aiXiv 성과판 / Research achievements](aixiv/README.md)는 공개된 실제 논문과 원래 난제, 입증 범위, 버전 및 게재 목록 상태를 구분합니다.
- **[논문 제출 체크리스트 / Submission quality gates](aixiv/quality-checklist.md)** 를 모든 신규 원고 및 수정판의 최종 검수에 사용하십시오. 원전·정리번호, 외부 의존성, 실제 재현 명령/기대 출력, 판본 SHA, 조건부 및 부분 결과의 정확한 표기는 필수입니다.
- aiXiv 등록이나 목록 등재를 독립 검증·동료심사·난제 전체 해결과 혼동하지 마십시오. 실행하지 않은 형식 검증도 주장하지 않습니다.
- 검수에 미통과된 원고는 공개하지 말고 최초 오류와 대응책을 기록합니다. 공개 전 연구 자료와 개인 정보는 이 저장소에 올리지 않습니다.
- Update the achievements board only after an actual public aiXiv receipt; keep the original problem, contribution, and verification status separate. The checklist applies to every paper and revision alongside the existing Lean-specific rules above.

## English summary

- Public repository of Lean 4 files for Yun Jong Seok's work on the Riemann Hypothesis. No papers are included.
- `rhlean/` proves the implication **(G) ⇒ RH** (`Glog_implies_RH`). **(G) is not proved, so this does not prove RH.**
- `grh-lean/` is an unmodified copy of lsernau/grh-lean (commit `72fead10`), a Lean proof based on Levent Alpöge's.
- Check results: the Actions tab, each run's summary, and its log artifacts (kept 90 days). Anyone can read them without signing in.
- To rerun: clone, then `lake exe cache get` and the scripts in `scripts/`. Pass means exit code 0, no `sorry`, no `axiom` declaration, a `#print axioms` line in every file, and only `propext`, `Classical.choice`, `Quot.sound` in every `#print axioms` line.
- Lean checks Lean files, not PDFs. Report only results confirmed from an Actions run or a log you produced.
