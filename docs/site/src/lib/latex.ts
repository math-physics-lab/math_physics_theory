// Renders the LaTeX statements exported by `docbuild/ExportLatex.lean`.

import katex from 'katex';
import { constUrl } from './docs';

/** Names in the LaTeX link to `decl:<name>`; `\href` isn't used for anything else. */
const DECL = 'decl:';

function escapeAttribute(s: string): string {
	return s.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;');
}

/** Left-aligned lines. */
export function alignLines(lines: string[]): string {
	return `\\begin{aligned}&${lines.join('\\\\&')}\\end{aligned}`;
}

/** Renders `tex`, which can have several lines, to HTML. Invalid LaTeX fails the build. */
export function renderLatex(tex: string, displayMode = false): string {
	const html = katex.renderToString(tex.includes('\n') ? alignLines(tex.split('\n')) : tex, {
		displayMode,
		throwOnError: true,
		strict: 'error',
		trust: (context) => context.command === '\\href' && !!context.url?.startsWith(DECL),
	});
	// In both the visible HTML and the MathML for screen readers.
	return html.replace(/ href="decl:([^"]*)"/g, (_, escaped: string) => {
		const name = escaped.replace(/&#x27;|&#39;/g, "'").replace(/&amp;/g, '&');
		const href = constUrl(name);
		if (!href) throw new Error(`LaTeX links to ${name}, which isn't documented`);
		return ` href="${escapeAttribute(href)}" title="${escapeAttribute(name)}"`;
	});
}
